import Langlands.Ngo.Hitchin.PicardModification
import Langlands.GroupScheme.TorsorExtension
import Langlands.GroupScheme.TorsorModificationProof
import Langlands.GroupScheme.TorsorTwistProof
import Langlands.AlgebraicGeometry.EtaleMarkedNeighborhoodProof
import Langlands.AlgebraicGeometry.FiniteSchemeRelation
import Langlands.AlgebraicGeometry.AlgebraicSpace.CoproductChart
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Langlands.AnthropicFLT.P2M.Sol.S_AlgebraicGeometry_IsZariskiLocalAtTarget_sigmaMap

/-! # Lifting torsors by lifting changes of frame on punctured neighbourhoods -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.CurveTorsorLifting

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {S : Scheme.{u}} {H G : GroupScheme S} (q : H ⟶ G) (R : FppfTorsor G)

/-- Glue the lifted transition, then compare the extension of structure group
with the original bundle by uniqueness with given frames. -/
theorem of_modification [Smooth H.X.hom] [IsAffineHom H.X.hom]
    [Smooth G.X.hom] [IsAffineHom G.X.hom]
    (Q : ModificationSquare S) (g : Q.K ⟶ H.X)
    (hr : IsModification Q.i Q.j (g ≫ q.hom.hom) R) :
    ∃ P : FppfTorsor H, Nonempty (Along q P R) := by
  have : IsOpenImmersion (𝟙 H : H ⟶ H).hom.hom.left :=
    inferInstanceAs (IsOpenImmersion (𝟙 H.X.left))
  have : IsOpenImmersion (𝟙 G : G ⟶ G).hom.hom.left :=
    inferInstanceAs (IsOpenImmersion (𝟙 G.X.left))
  obtain ⟨P, s, t, ht⟩ := (torsorModificationStatement S H H (𝟙 H) Q.U Q.D Q.K
    Q.i Q.j Q.overlap Q.excision g).1
  obtain ⟨F, ⟨a⟩⟩ := Along.exists_extension twistedTorsorStatement q P
  have he : Q.j ≫ t ≫ a.hom = (g ≫ q.hom.hom) • (Q.i ≫ s ≫ a.hom) := by
    rw [← Category.assoc, ht, a.equivariant, Category.assoc]
  obtain ⟨s', t', ht'⟩ := hr
  obtain ⟨e, _⟩ := ((torsorModificationStatement S G G (𝟙 G) Q.U Q.D Q.K
    Q.i Q.j Q.overlap Q.excision (g ≫ q.hom.hom)).2.1 F R (s ≫ a.hom) (t ≫ a.hom)
      s' t' he ht').exists
  refine ⟨P, ⟨⟨a.hom ≫ e.iso.hom, ?_⟩⟩⟩
  intro W h p
  rw [← Category.assoc, a.equivariant, e.equivariant, Category.assoc]

variable {U : Over S} (s : U ⟶ R.X)

/-- An étale piece with a frame and a lifted change of frame above the open piece. -/
structure Chart where
  D : Over S
  K : Over S
  i : K ⟶ U
  j : K ⟶ D
  etale : Etale D.hom
  op : IsOpenImmersion j.left
  cover : D.hom ⁻¹' Set.range U.hom = Set.range j.left
  t : D ⟶ R.X
  g : K ⟶ H.X
  transition : j ≫ t = (g ≫ q.hom.hom) • (i ≫ s)

attribute [instance] Chart.etale Chart.op

variable {q R s}

namespace Chart

/-- The punctured neighbourhood is a pullback. -/
theorem square [IsOpenImmersion U.hom] (C : Chart q R s) :
    IsPullback C.i.left C.j.left U.hom C.D.hom :=
  IsOpenImmersion.isPullback _ _ _ _ ((Over.w C.j).trans (Over.w C.i).symm)
    (Opens.ext C.cover)

/-- A change of frame remains lifted on a smaller étale piece. -/
theorem restrict [IsOpenImmersion U.hom] (C : Chart q R s)
    {D K : Over S} (r : D ⟶ C.D) (i : K ⟶ U) (j : K ⟶ D) :
    ∃ g : K ⟶ H.X, j ≫ r ≫ C.t = (g ≫ q.hom.hom) • (i ≫ s) := by
  let m := C.square.lift i.left (j ≫ r).left ((Over.w i).trans (Over.w (j ≫ r)).symm)
  have hi : m ≫ C.i.left = i.left := C.square.lift_fst ..
  have hj : m ≫ C.j.left = (j ≫ r).left := C.square.lift_snd ..
  let l : K ⟶ C.K := Over.homMk m (by rw [← Over.w C.i, ← Category.assoc, hi, Over.w])
  have hi' : l ≫ C.i = i := Over.OverMorphism.ext hi
  have hj' : l ≫ C.j = j ≫ r := Over.OverMorphism.ext hj
  refine ⟨l ≫ C.g, ?_⟩
  have he := congrArg (l ≫ ·) C.transition
  rwa [ModObj.comp_smul, ← Category.assoc l C.i, hi', ← Category.assoc l C.j,
    hj', Category.assoc j, ← Category.assoc l C.g] at he

/-- Shrink about a section over the closed complement to obtain excision. -/
theorem lift [IsOpenImmersion U.hom] [Smooth H.X.hom] [IsAffineHom H.X.hom]
    [Smooth G.X.hom] [IsAffineHom G.X.hom] (C : Chart q R s)
    {Z : Scheme.{u}} (z : Z ⟶ S) [IsClosedImmersion z]
    (hz : Set.range U.hom = (Set.range z)ᶜ) (a : Z ⟶ C.D.left) (ha : a ≫ C.D.hom = z) :
    ∃ P : FppfTorsor H, Nonempty (Along q P R) := by
  obtain ⟨V, _, _, _, hv, _, _, he⟩ :=
    Langlands.AlgebraicGeometry.etaleMarkedNeighborhood S Z C.D.left z C.D.hom a ha
  let d := V.ι ≫ C.D.hom
  let Q : ModificationSquare S := {
    U := U
    D := Over.mk d
    K := Over.mk (pullback.fst U.hom d ≫ U.hom)
    i := Over.homMk (pullback.fst U.hom d) rfl
    j := Over.homMk (pullback.snd U.hom d) pullback.condition.symm
    openPiece := inferInstance
    etalePiece := hv
    overlap := IsPullback.of_hasPullback _ _
    excision := he _ U.hom hz }
  let r : Q.D ⟶ C.D := Over.homMk V.ι rfl
  obtain ⟨g, hg⟩ := C.restrict r Q.i Q.j
  exact of_modification q R Q g ⟨s, r ≫ C.t, hg⟩

open Langlands.AlgebraicGeometry.AlgebraicSpace.CoproductChart

variable {I : Type u} (C : I → Chart q R s)

/-- Take the disjoint union of the neighbourhoods as well as their overlaps. -/
def assemble : Chart q R s where
  D := sigmaOver (fun a => (C a).D)
  K := sigmaOver (fun a => (C a).K)
  i := sigmaOverDesc _ (fun a => (C a).i)
  j := sigmaOverDesc _ (fun a => (C a).j ≫ sigmaOverι (fun a => (C a).D) a)
  etale := IsZariskiLocalAtSource.sigmaDesc (P := @Etale) (fun a => (C a).etale)
  op := by
    change IsOpenImmersion (Limits.Sigma.map (fun a => (C a).j.left))
    exact P2MW.S_AlgebraicGeometry_IsZariskiLocalAtTarget_sigmaMap.solution
      @IsOpenImmersion _ (fun a => (C a).op)
  cover := by
    let D := fun a => (C a).D.left
    let K := fun a => (C a).K.left
    let d : (∐ D) ⟶ S := Sigma.desc fun a => (C a).D.hom
    let j : (∐ K) ⟶ ∐ D := Limits.Sigma.map fun a => (C a).j.left
    change d ⁻¹' Set.range U.hom = Set.range j
    have hj (a : I) : Sigma.ι K a ≫ j = (C a).j.left ≫ Sigma.ι D a := Sigma.ι_map ..
    have hd (a : I) : Sigma.ι D a ≫ d = (C a).D.hom := Sigma.ι_comp_desc ..
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨⟨a, x⟩, rfl⟩ := (sigmaMk D).surjective x
      rw [sigmaMk_mk] at hx ⊢
      change d (Sigma.ι D a x) ∈ Set.range U.hom at hx
      rw [← Scheme.Hom.comp_apply, hd] at hx
      obtain ⟨y, rfl⟩ := (C a).cover.le hx
      exact ⟨Sigma.ι K a y, by rw [← Scheme.Hom.comp_apply, hj, Scheme.Hom.comp_apply]⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨⟨a, x⟩, rfl⟩ := (sigmaMk K).surjective x
      rw [sigmaMk_mk]
      change d (j (Sigma.ι K a x)) ∈ Set.range U.hom
      rw [← Scheme.Hom.comp_apply (Sigma.ι K a), hj, Scheme.Hom.comp_apply,
        ← Scheme.Hom.comp_apply (Sigma.ι D a), hd]
      exact (C a).cover.ge ⟨x, rfl⟩
  t := sigmaOverDesc _ (fun a => (C a).t)
  g := sigmaOverDesc _ (fun a => (C a).g)
  transition := by
    apply Over.OverMorphism.ext
    apply Sigma.hom_ext
    intro a
    let K := fun a => (C a).K
    let D := fun a => (C a).D
    have he : sigmaOverι K a ≫ sigmaOverDesc K (fun b => (C b).j ≫ sigmaOverι D b) ≫
        sigmaOverDesc D (fun b => (C b).t) = sigmaOverι K a ≫
          ((sigmaOverDesc K (fun b => (C b).g) ≫ q.hom.hom) •
            (sigmaOverDesc K (fun b => (C b).i) ≫ s)) := by
      rw [ι_desc_assoc, Category.assoc, ι_desc, ModObj.comp_smul, ι_desc_assoc,
        ι_desc_assoc, (C a).transition]
    exact congrArg Over.Hom.left he

end Chart

/-- A local lifted change of frame around each of finitely many rational
points suffices, with no requirement on the other points in the étale fibres. -/
theorem of_charts [IsOpenImmersion U.hom] [Smooth H.X.hom] [IsAffineHom H.X.hom]
    [Smooth G.X.hom] [IsAffineHom G.X.hom]
    {k : Type u} [Field k] (f : S ⟶ Spec (.of k)) [IsSeparated f]
    (B : Set S) (hB : B.Finite) (hU : Set.range U.hom = Bᶜ)
    (h : ∀ x : B, ∃ (C : Chart q R s) (a : Spec (.of k) ⟶ C.D.left),
      a ≫ C.D.hom ≫ f = 𝟙 _ ∧ ∀ p, (a ≫ C.D.hom) p = x.val) :
    ∃ P : FppfTorsor H, Nonempty (Along q P R) := by
  classical
  choose C a ha hx using h
  have : Finite B := hB.to_subtype
  let e := (Finite.equivFin B).symm
  let F := fun _ : Fin (Nat.card B) => Spec (.of k)
  let D := fun x => (C x).D.left
  let b : (∐ F) ⟶ (Chart.assemble C).D.left :=
    Sigma.desc fun i => a (e i) ≫ Sigma.ι D (e i)
  let z := b ≫ (Chart.assemble C).D.hom
  have hz (i) : Sigma.ι F i ≫ z = a (e i) ≫ (C (e i)).D.hom := by
    change Sigma.ι F i ≫ Sigma.desc (fun j => a (e j) ≫ Sigma.ι D (e j)) ≫
      Sigma.desc (fun x => (C x).D.hom) = _
    rw [Sigma.ι_comp_desc_assoc, Category.assoc, Sigma.ι_comp_desc]
  have hpt (i) (p : F i) : z (Sigma.ι F i p) = (e i).val := by
    rw [← Scheme.Hom.comp_apply, hz, hx]
  have : IsClosedImmersion z := by
    apply Langlands.AlgebraicGeometry.isClosedImmersion_of_finite_coproduct
    · intro i
      rw [hz]
      exact isClosedImmersion_of_comp_eq_id f _ (by rw [Category.assoc, ha])
    · intro x y hxy
      obtain ⟨i, x, rfl⟩ := (sigmaOpenCover F).exists_eq x
      obtain ⟨j, y, rfl⟩ := (sigmaOpenCover F).exists_eq y
      change z (Sigma.ι F i x) = z (Sigma.ι F j y) at hxy
      rw [hpt, hpt] at hxy
      obtain rfl := e.injective (Subtype.ext hxy)
      rw [show x = y from @Subsingleton.elim (PrimeSpectrum k) _ x y]
  have hr : Set.range z = B := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨i, y, rfl⟩ := (sigmaOpenCover F).exists_eq y
      change z (Sigma.ι F i y) ∈ B
      rw [hpt]
      exact (e i).property
    · intro hx'
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hx'⟩
      exact ⟨Sigma.ι F i (IsLocalRing.closedPoint k), by rw [hpt, hi]⟩
  exact (Chart.assemble C).lift z (by rw [hr, hU]) b rfl

end Langlands.Ngo.Hitchin.CurveTorsorLifting
