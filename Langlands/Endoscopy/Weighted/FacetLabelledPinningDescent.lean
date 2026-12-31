import Langlands.Endoscopy.Weighted.FacetChartTorusDescent
import Langlands.Endoscopy.Weighted.FacetRootRestriction
import Langlands.Endoscopy.Weighted.FacetSplitWordData
import Langlands.GroupScheme.Rational.ClassFunctionsTorusSeparationReduction
import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.GroupScheme.Reductive.RootDatumExistence
import Langlands.GroupScheme.Reductive.RootPinningFromSplitTorus
import Langlands.GroupScheme.Torus.MaximalBaseChangeReflection
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Descent.ClosedSubgroups

/-! # A pinning with prescribed geometric torus labels -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard SplitWordModel
open scoped CategoryTheory.MonObj

universe i x y u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 120000

variable {l E : Type u} [Field l] [Field E] [Algebra l E]
  {H : GroupScheme (Spec (CommRingCat.of l))} [IsAffineHom H.X.hom]
  {M : GroupScheme (Spec (CommRingCat.of E))} [IsAffineHom M.X.hom]
  {D : BasedDatum.{i,x,y}} {R : Set D.I}

local notation "b" => algebraBaseMap l E
local notation "BC" => GroupScheme.baseChange b
local notation "TC" => CommGroupScheme.baseChange b

private theorem torusModel (l : Type u) [Field l] [Algebra l E]
    {U : CommGroupScheme (Spec (CommRingCat.of E))} (hu : IsSplitTorus U.toGrp) :
    ∃ T : CommGroupScheme (Spec (CommRingCat.of l)), IsSplitTorus T.toGrp ∧
      Nonempty ((CommGroupScheme.baseChange (algebraBaseMap l E)).obj T ≅ U) := by
  obtain ⟨I, _, ⟨f⟩⟩ := hu
  let T := splitTorus.commGroupScheme (Spec (CommRingCat.of l)) I
  let e := splitTorus.baseChangeIso (algebraBaseMap l E) I ≪≫ f.symm
  refine ⟨T, isSplitTorus_splitTorus I, ⟨?_⟩⟩
  exact { hom := Additive.ofMul e.hom
          inv := Additive.ofMul e.inv
          hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
          inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }

private theorem matchPoint {U V : CommGroupScheme (Spec (CommRingCat.of E))}
    (hu : IsSplitTorus U.toGrp) (e : V ⟶ U) (σ : E ≃ₐ[l] E)
    {x y : Lie.AffinePoints V.toGrp E}
    (he : ∀ χ : characterLattice V,
      σ (Lie.characterValue χ x : E) = (Lie.characterValue χ y : E))
    {z : Lie.AffinePoints U.toGrp E}
    (hz : ∀ χ : characterLattice U,
      σ (Lie.characterValue χ (x ≫ (CommGroupScheme.groupHom e).hom.hom) : E) =
        (Lie.characterValue χ z : E)) : z = y ≫ (CommGroupScheme.groupHom e).hom.hom := by
  apply hu.point_ext_characters
  intro χ
  apply (Gm.affinePointsEquiv (R := CommRingCat.of E)
    ((algSpec (CommRingCat.of E)).obj (Opposite.op (CommAlgCat.of E E))).hom).injective
  apply Units.ext
  have h := he (e ≫ χ)
  rw [Lie.characterValue_comp, Lie.characterValue_comp] at h
  exact (hz χ).symm.trans h

private theorem reflectMaximal {T : CommGroupScheme (Spec (CommRingCat.of l))}
    (hT : IsSplitTorus T.toGrp) {m : T.toGrp ⟶ H}
    (h : IsMaximalTorus (T := (TC).obj T) ((BC).map m)) : IsMaximalTorus m := by
  let : IsAffineHom T.toGrp.X.hom := hT.isAffineHom
  let : IsAffine T.toGrp.X.left := isAffine_of_isAffineHom T.toGrp.X.hom
  let : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  let : Flat b := (fieldExtension_fpqc l E).2.1
  let : Surjective b := (fieldExtension_fpqc l E).1
  exact IsMaximalTorus.of_baseChange (IsClosedSubgroup.of_baseChange_of_isAffine b h.2.1) h

private theorem descendInclusion [IsGalois l E] [Infinite E]
    {U : CommGroupScheme (Spec (CommRingCat.of E))} (hu : IsSplitTorus U.toGrp)
    (i : U.toGrp ⟶ (BC).obj H) (hi : IsMaximalTorus i)
    (hg : ∀ (σ : E ≃ₐ[l] E) (x : Lie.AffinePoints U.toGrp E),
      ∃ z : Lie.AffinePoints U.toGrp E,
        Lie.affineMap H σ.toAlgHom (Lie.affineBaseChangeEquiv l E H E (x ≫ i.hom.hom)) =
          Lie.affineBaseChangeEquiv l E H E (z ≫ i.hom.hom) ∧
        ∀ χ : characterLattice U, σ (Lie.characterValue χ x : E) = (Lie.characterValue χ z : E)) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of l))) (m : T.toGrp ⟶ H)
      (e : (TC).obj T ≅ U), IsSplitTorus T.toGrp ∧ IsMaximalTorus m ∧
        (BC).map m = CommGroupScheme.groupHom e.hom ≫ i := by
  obtain ⟨T, hT, ⟨e⟩⟩ := torusModel l hu
  let v : ((TC).obj T).toGrp ≅ U.toGrp :=
    { hom := CommGroupScheme.groupHom e.hom
      inv := CommGroupScheme.groupHom e.inv
      hom_inv_id := congrArg Additive.toMul e.hom_inv_id
      inv_hom_id := congrArg Additive.toMul e.inv_hom_id }
  obtain ⟨m, hm⟩ := descendHom hT (v.hom ≫ i) (fun σ x y he => by
    obtain ⟨z, hz, hχ⟩ := hg σ (x ≫ v.hom.hom.hom)
    have h : z = y ≫ v.hom.hom.hom := matchPoint hu e.hom σ he hχ
    rw [h] at hz
    rw [Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc]
    exact hz)
  refine ⟨T, m, e, hT, reflectMaximal (E := E) hT ?_, hm⟩
  rw [hm]
  exact hi.iso_comp v

private theorem descendPinning [IsGalois l E] [Infinite E] (red : IsConnectedReductive H)
    (p : SplitPinning M) (f : M ≅ (BC).obj H)
    (hg : ∀ (σ : E ≃ₐ[l] E) (x : Lie.AffinePoints p.torus.toGrp E),
      ∃ z : Lie.AffinePoints p.torus.toGrp E,
        Lie.affineMap H σ.toAlgHom (Lie.affineBaseChangeEquiv l E H E
          (x ≫ (p.inclusion ≫ f.hom).hom.hom)) =
          Lie.affineBaseChangeEquiv l E H E (z ≫ (p.inclusion ≫ f.hom).hom.hom) ∧
        ∀ χ : characterLattice p.torus, σ (Lie.characterValue χ x : E) =
          (Lie.characterValue χ z : E)) :
    ∃ (q : SplitPinning H) (e : (TC).obj q.torus ≅ p.torus),
      (BC).map q.inclusion = CommGroupScheme.groupHom e.hom ≫ p.inclusion ≫ f.hom := by
  obtain ⟨T, m, e, hT, hm, he⟩ := descendInclusion p.isSplitTorus _
    (p.isMaximalTorus.comp_iso f) hg
  obtain ⟨J, _, P, hP⟩ := rootDatumExistence l H red T hT m hm
  let : P.IsReduced := hP.2
  exact ⟨{ isConnectedReductive := red
           torus := T
           inclusion := m
           isSplitTorus := hT
           isMaximalTorus := hm
           rootIndex := J
           rootDatum := P
           isRootDatum := hP.1
           isReduced := hP.2
           base := Langlands.LinearAlgebra.RootDatumBase.base P
           pinning := RootPinning.ofSplitMaximalTorus red hT m hm P hP.1 _ }, e, he⟩

private theorem transportLabels {N : GroupScheme (Spec (CommRingCat.of E))}
    [IsAffineHom N.X.hom] {p : SplitPinning M} (L : LeviCoordinates p D R)
    (raw : R → Additive (lieKernel M E))
    (hw : ∀ a : R, raw a ∈ weightSpace p.inclusion (L.weight (D.datum.root a)))
    (hn : ∀ a : R, raw a ≠ 0) (q : SplitPinning N) (f : M ≅ N) (e : q.torus ≅ p.torus)
    (he : q.inclusion = CommGroupScheme.groupHom e.hom ≫ p.inclusion ≫ f.hom) :
    ∃ L' : LeviCoordinates q D R, ∀ χ, L'.weight χ = e.hom ≫ L.weight χ := by
  have hs : (CommGroupScheme.groupHom e.inv ≫ q.inclusion) ≫ f.inv = p.inclusion := by
    rw [he, ← Category.assoc]
    change (CommGroupScheme.groupHom (e.inv ≫ e.hom) ≫ p.inclusion ≫ f.hom) ≫ f.inv = _
    rw [Iso.inv_hom_id]
    change (𝟙 _ ≫ p.inclusion ≫ f.hom) ≫ f.inv = _
    rw [Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hr (a : R) : raw a ∈ LinearMap.range (Lie.targetMapLinear f.inv E) ↔ a.val ∈ R :=
    ⟨fun _ => a.property, fun _ => ⟨_, Lie.targetMapLinear_hom_inv f E (raw a)⟩⟩
  exact ⟨L.ofRootImage (q := q) (e := e.symm) hs hw hn (Set.Subset.refl R) hr, fun χ => rfl⟩

private theorem restrictLabels (q : SplitPinning H)
    (L : LeviCoordinates (q.baseChangeField (K := E)) D R) :
    ∃ J : LeviCoordinates q D R, ∀ χ,
      characterLattice.baseChange b q.torus (J.weight χ) = L.weight χ := by
  let d := q.baseChangeRootDatumEquiv (F := E)
  refine ⟨transportLevi (p₁ := q.baseChangeField (K := E)) (p₂ := q) L d.symm, fun χ => ?_⟩
  exact d.weightEquiv.apply_symm_apply (L.weight χ)

private theorem comparePoints {U : CommGroupScheme (Spec (CommRingCat.of E))}
    {T : CommGroupScheme (Spec (CommRingCat.of l))} (m : T.toGrp ⟶ H)
    (n : U.toGrp ⟶ (BC).obj H) (e : (TC).obj T ≅ U)
    (he : (BC).map m = CommGroupScheme.groupHom e.hom ≫ n)
    (t : Lie.AffinePoints T.toGrp l) :
    ∃ x : Lie.AffinePoints U.toGrp E,
      Lie.affineMap H (Algebra.ofId l E) (t ≫ m.hom.hom) =
        Lie.affineBaseChangeEquiv l E H E (x ≫ n.hom.hom) ∧
      ∀ (χ : characterLattice T) (ψ : characterLattice U),
        characterLattice.baseChange b T χ = e.hom ≫ ψ →
        algebraMap l E (Lie.characterValue χ t : l) = (Lie.characterValue ψ x : E) := by
  obtain ⟨y, hy⟩ := (Lie.affineBaseChangeEquiv l E T.toGrp E).surjective
    (Lie.affineMap T.toGrp (Algebra.ofId l E) t)
  refine ⟨y ≫ (CommGroupScheme.groupHom e.hom).hom.hom, ?_, fun χ ψ h => ?_⟩
  · rw [Category.assoc, ← Grp.comp_hom_hom, ← he, Lie.affineBaseChangeEquiv_target, hy,
      Lie.affineMap_apply, Lie.affineMap_apply, Category.assoc]
  · have h₁ := Lie.characterValue_baseChange l E χ y
    rw [hy, CoordinateWeights.characterValue_affineMap] at h₁
    have h₂ := congrArg (fun ω : characterLattice ((TC).obj T) => Lie.characterValue ω y) h
    exact congrArg Units.val (h₁.symm.trans (h₂.trans (Lie.characterValue_comp e.hom ψ y)))

/-- Descend a split pinning's labelled torus with its integral root coordinates.
The pinning over the smaller field can be chosen afresh on that torus. -/
theorem exists_labelledPinning [IsGalois l E] [Infinite E] (red : IsConnectedReductive H)
    {p : SplitPinning M} (L : LeviCoordinates p D R)
    (raw : R → Additive (lieKernel M E))
    (hw : ∀ a : R, raw a ∈ weightSpace p.inclusion (L.weight (D.datum.root a)))
    (hn : ∀ a : R, raw a ≠ 0) (f : M ≅ (BC).obj H)
    (hg : ∀ (σ : E ≃ₐ[l] E) (x : Lie.AffinePoints p.torus.toGrp E),
      ∃ z : Lie.AffinePoints p.torus.toGrp E,
        Lie.affineMap H σ.toAlgHom (Lie.affineBaseChangeEquiv l E H E
          (x ≫ (p.inclusion ≫ f.hom).hom.hom)) =
          Lie.affineBaseChangeEquiv l E H E (z ≫ (p.inclusion ≫ f.hom).hom.hom) ∧
        ∀ χ : D.X, σ (Lie.characterValue (L.weight χ) x : E) =
          (Lie.characterValue (L.weight χ) z : E)) :
    ∃ (q : SplitPinning H) (J : LeviCoordinates q D R),
      ∀ t : Lie.AffinePoints q.torus.toGrp l, ∃ x : Lie.AffinePoints p.torus.toGrp E,
        Lie.affineMap H (Algebra.ofId l E) (t ≫ q.inclusion.hom.hom) =
          Lie.affineBaseChangeEquiv l E H E (x ≫ (p.inclusion ≫ f.hom).hom.hom) ∧
        ∀ χ : D.X, algebraMap l E (Lie.characterValue (J.weight χ) t : l) =
          (Lie.characterValue (L.weight χ) x : E) := by
  obtain ⟨q, e, he⟩ := descendPinning red p f (fun σ x => by
    obtain ⟨z, hz, hw'⟩ := hg σ x
    refine ⟨z, hz, fun χ => ?_⟩
    obtain ⟨χ, rfl⟩ := L.weight.surjective χ
    exact hw' χ)
  let : IsAffineHom ((BC).obj H).X.hom := by
    change IsAffineHom (Limits.pullback.snd H.X.hom b)
    infer_instance
  obtain ⟨L', hL'⟩ := transportLabels L raw hw hn (q.baseChangeField (K := E)) f e he
  obtain ⟨J, hJ⟩ := restrictLabels (E := E) q L'
  refine ⟨q, J, fun t => ?_⟩
  obtain ⟨x, hx, hχ⟩ := comparePoints q.inclusion (p.inclusion ≫ f.hom) e he t
  exact ⟨x, hx, fun χ => hχ _ _ ((hJ χ).trans (hL' χ))⟩

end Langlands.Endoscopy.Weighted.Facet.Chart
