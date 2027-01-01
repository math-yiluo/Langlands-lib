import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransfer
import Langlands.Stabilization.Elliptic.RepresentativeTransport

/-! # The principal elliptic triple and its regular classes -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Endoscopy.Data
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
variable {L : MatrixLGroup Gal(AlgebraicClosure F/F)}

local notation "K" => AlgebraicClosure F
local notation "BCK" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "TCK" => CommGroupScheme.baseChange (algebraBaseMap F K)

/-- The centralizer of a strongly regular representative remains represented by its torus
after base change to the algebraic closure. -/
theorem _root_.Langlands.Stabilization.Elliptic.StrongRepresentative.isRepresentedBy_baseChange
    (r : StrongRepresentative F G) :
    ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).pointCentralizer
        (rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F K)).map r.a.inclusion)
          (baseChangeSectionHom (algebraBaseMap F K) r.a.torus.toGrp r.t)) |>.IsRepresentedBy
      ((GroupScheme.baseChange (algebraBaseMap F K)).map r.a.inclusion) := by
  have hb := r.centralizer.baseChange (algebraBaseMap F K)
  rw [pointCentralizer_baseChange] at hb
  convert hb using 2
  rw [rationalPoints.map_apply, ← baseChangeSectionHom_naturality]
  rfl

/-- The principal endoscopic datum `(ᴸG, 1)` of the untwisted matrix group, with trivial
cocycles. The section of `ᴸG → Gal(F̄/F)` is the one supplied by the dual model. -/
def principalDatum (M : DualModel F G L) :
    EndoscopicDatum L.untwisted (1 : Gal(AlgebraicClosure F/F) → ComplexGL L.n) where
  group := L.untwisted.group
  le := le_rfl
  isClosed := by
    convert isClosed_univ
    ext x
    simp
  s := 1
  s_mem := by
    change (1 : ComplexGL L.untwisted.n) * (1 : ComplexGL L.untwisted.n)⁻¹ ∈ L.untwisted.dual
    rw [inv_one, mul_one]
    exact L.untwisted.dual.one_mem
  semisimple := by
    rw [Units.val_one, Matrix.toLin'_one]
    exact Module.End.isSemisimple_id
  dual_eq := by
    have hset : {g : ComplexGL L.untwisted.n | g ∈ L.untwisted.dual ∧ 1 * g = g * 1} =
        {g | MonoidHom.inl (ComplexGL L.untwisted.n) Gal(AlgebraicClosure F/F) g ∈
          L.untwisted.group} := by
      ext g
      simp only [one_mul, mul_one, and_true]
      rfl
    rw [hset]
    exact (IsPreconnected.connectedComponentIn L.untwisted.connected.isPreconnected
      L.untwisted.group.one_mem).symm
  split := by
    obtain ⟨c, hc, hmem⟩ := M.section_exists
    exact ⟨c.prod (MonoidHom.id _), hc.prodMk continuous_id, fun w => ⟨hmem w, rfl⟩⟩
  cocycle := 1
  isCocycle := ⟨continuous_const, fun _ => (center L).one_mem, fun _ _ _ => by simp⟩
  cohomologous := ⟨1, (center L).one_mem, fun _ _ => by simp⟩
  conj := fun _ _ => by simp

theorem principalDatum_group (M : DualModel F G L) : (principalDatum M).group = L.group := rfl

theorem principalDatum_s (M : DualModel F G L) : (principalDatum M).s = 1 := rfl

/-- The principal datum is elliptic: an element of `Ĝ` commuting with all of `ᴸG` is
central in `Ĝ`. -/
theorem principalDatum_isElliptic (M : DualModel F G L) : (principalDatum M).IsElliptic := by
  intro h hh
  obtain ⟨hd, hc⟩ := connectedComponentIn_subset _ _ hh
  refine ⟨hd, Subgroup.mem_centralizer_iff.mpr fun g hg => ?_⟩
  have e := hc (MonoidHom.inl (ComplexGL L.n) Gal(AlgebraicClosure F/F) g) hg
  have e1 := congrArg Prod.fst e
  simpa using e1.symm

/-- The trivial central cocycle is locally trivial at every place. -/
theorem isLocallyTrivialAt_one {U : Type} [Group U] (d : U →* Gal(AlgebraicClosure F/F)) :
    IsLocallyTrivialAt L (1 : Gal(AlgebraicClosure F/F) → ComplexGL L.n) d :=
  ⟨1, (center L).one_mem, fun _ _ _ => by simp⟩

variable [NumberField F]

/-- Every elliptic triple realizes itself through the identity, with dual element `1`. -/
theorem _root_.Langlands.Stabilization.Elliptic.GaloisEllipticTriple.realizes_refl
    (A : GaloisEllipticTriple F L) : A.Realizes A (Iso.refl _) 1 := by
  refine ⟨⟨L.dual.one_mem, ?_, 1, (center L).one_mem, by simp⟩,
    fun b => ⟨b, Iso.refl _, ?_, 1, A.D.dual.one_mem, fun z => ?_⟩⟩
  · rw [map_one, map_one, one_smul]
  · change b.inclusion ≫ 𝟙 _ = 𝟙 _ ≫ b.inclusion
    rw [Category.comp_id, Category.id_comp]
  · change 1 * (1 * A.model.embed b (dualPullback b b ((TCK).map (𝟙 _)) z) * 1⁻¹) * 1⁻¹ =
      A.model.embed b z
    rw [CategoryTheory.Functor.map_id, dualPullback_id]
    group

/-- Every elliptic triple is equivalent to itself. -/
theorem _root_.Langlands.Stabilization.Elliptic.GaloisEllipticTriple.equivalent_refl
    (A : GaloisEllipticTriple F L) : A.Equivalent A :=
  ⟨Iso.refl _, 1, A.realizes_refl⟩

/-- The principal split elliptic triple `(G, ᴸG, 1)` of a quasi-split group with a dual model. -/
def splitPrincipalTriple (M : DualModel F G L) (hG : IsQuasiSplit G) : EllipticTriple F L where
  a := 1
  D := principalDatum M
  elliptic := principalDatum_isElliptic M
  finite_lift _ := isLocallyTrivialAt_one _
  real_lift _ := isLocallyTrivialAt_one _
  H := G
  quasiSplit := hG
  connected := L.connected
  model := M

/-- The principal elliptic triple, the general triple of the split principal triple. -/
def principalTriple (M : DualModel F G L) (hG : IsQuasiSplit G) : GaloisEllipticTriple F L :=
  (splitPrincipalTriple M hG).toGalois

/-- The identity of a torus is admissible for the principal triple. -/
theorem admissibleVia_principal (M : DualModel F G L) (hG : IsQuasiSplit G) (a : Choice F G) :
    AdmissibleVia M (principalTriple M hG) a a (Iso.refl _) 1 := by
  refine ⟨L.dual.one_mem, fun z => ?_⟩
  change 1 * M.embed a (dualPullback a a (𝟙 _) z) * 1⁻¹ = M.embed a z
  rw [dualPullback_id, one_mul, inv_one, mul_one]

/-- Every strongly regular representative has strongly regular image for the principal
triple, through the identity of its torus. -/
theorem hasStrongImage_principal (M : DualModel F G L) (hG : IsQuasiSplit G)
    (r : StrongRepresentative F G) : HasStrongImage M (principalTriple M hG) r := by
  refine ⟨r.a, Iso.refl _, 1, admissibleVia_principal M hG r.a, ?_⟩
  exact r.isRepresentedBy_baseChange

/-- The stable class of a strongly regular elliptic class, as a class of the principal
triple. -/
def principalClass (M : DualModel F G L) (hG : IsQuasiSplit G) (c : StrongClass F G) :
    EndoscopicClasses M (principalTriple M hG) :=
  ⟨c, hasStrongImage_principal M hG c.rep⟩

/-- Every class of the principal triple comes from the pair of the same class and the unit
of its Kottwitz group. -/
theorem comesFrom_principal (M : DualModel F G L) (hG : IsQuasiSplit G) (c : StrongClass F G) :
    ComesFrom M (principalTriple M hG) (principalClass M hG c) ⟨c, 1⟩ := by
  refine ⟨Iso.refl _, 1, 1, ?_, ?_, ?_, ?_⟩
  · rw [rationalPoints.map_apply]
    exact Category.comp_id _
  · rw [Functor.mapIso_refl]
    exact admissibleVia_principal M hG c.rep.a
  · change (1 : ComplexGL L.n) * 1 * 1⁻¹ = M.embed c.rep.a 1
    rw [map_one]
    group
  · exact map_one (toScDual c.rep.a)

/-- Every strongly regular representative of a triple isomorphic to the principal triple has
strongly regular image, through the maximal torus `e⁻¹ ∘ i` of `G`. -/
theorem hasStrongImage_of_realizes (M : DualModel F G L) (hG : IsQuasiSplit G)
    (B : GaloisEllipticTriple F L) (e : G ≅ B.H) (x : ComplexGL L.n)
    (h : (principalTriple M hG).Realizes B e x) (r : StrongRepresentative F B.H) :
    HasStrongImage M B r := by
  let BC := GroupScheme.baseChange (algebraBaseMap F K)
  let TC := CommGroupScheme.baseChange (algebraBaseMap F K)
  obtain ⟨⟨hx, -, -⟩, hR⟩ := h
  obtain ⟨a₀⟩ := nonempty_choice F G hG.isConnectedReductive
  let a : Choice F G := a₀.withTorus r.a.torus (r.a.inclusion ≫ e.inv)
    (r.a.isMaximal.comp_iso e.symm)
  obtain ⟨c, f, hf, y, hy, hyc⟩ := hR a
  have hf' : r.a.inclusion = CommGroupScheme.groupHom f.hom ≫ c.inclusion := by
    rw [← hf]
    change r.a.inclusion = (r.a.inclusion ≫ e.inv) ≫ e.hom
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hcmp : r.a.IsConjugationComparison K c 1 (TC.mapIso f) := by
    change BC.map r.a.inclusion ≫ ((BC.obj B.H).innerIso 1).hom =
      BC.map (CommGroupScheme.groupHom f.hom) ≫ BC.map c.inclusion
    rw [innerIso_one_hom, Category.comp_id, ← Functor.map_comp, ← hf']
  obtain ⟨w, hw, hwc⟩ := (B.model.compare r.a c (TC.mapIso f)).mp ⟨1, hcmp⟩
  refine ⟨a, Iso.refl _, (w * y * x)⁻¹, ⟨?_, fun z => ?_⟩, ?_⟩
  · have hwD : w ∈ B.D.dual := B.dual_eq ▸ hw
    have hw' : w ∈ L.dual := B.D.le hwD
    have hy' : y ∈ L.dual := B.D.le hy
    exact inv_mem (mul_mem (mul_mem hw' hy') hx)
  · have hz1 : dualPullback a c ((TCK).map f.hom) (dualPullback c a ((TCK).map f.inv) z) = z := by
      rw [dualPullback_comp, ← Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, dualPullback_id]
    have hz2 : dualPullback r.a c ((TCK).map f.hom)
        (dualPullback c a ((TCK).map f.inv) z) = z := hz1
    have h1 : y * (x * M.embed a z * x⁻¹) * y⁻¹ =
        B.model.embed c (dualPullback c a ((TCK).map f.inv) z) := by
      have h := hyc (dualPullback c a ((TCK).map f.inv) z)
      dsimp only at h
      rw [hz1] at h
      exact h
    have h2 : w * B.model.embed c (dualPullback c a ((TCK).map f.inv) z) * w⁻¹ =
        B.model.embed r.a z := by
      have h := hwc (dualPullback c a ((TCK).map f.inv) z)
      rw [Functor.mapIso_hom, hz2] at h
      exact h
    have h3 : dualPullback r.a a (𝟙 _) z = z := dualPullback_id a z
    change (w * y * x)⁻¹ * B.model.embed r.a (dualPullback r.a a (𝟙 _) z) *
      ((w * y * x)⁻¹)⁻¹ = M.embed a z
    rw [h3, ← h2, ← h1]
    group
  · have hb := isRepresentedBy_pointCentralizer_comp_iso ((BCK).mapIso e.symm) _
      r.isRepresentedBy_baseChange
    have hi : (BCK).map a.inclusion = (BCK).map r.a.inclusion ≫ ((BCK).mapIso e.symm).hom :=
      Functor.map_comp _ _ _
    have ht : rationalPoints.map (CommGroupScheme.groupHom (Iso.refl ((TCK).obj r.a.torus)).hom)
        (baseChangeSectionHom (algebraBaseMap F K) r.a.torus.toGrp r.t) =
        baseChangeSectionHom (algebraBaseMap F K) r.a.torus.toGrp r.t := by
      rw [rationalPoints.map_apply]
      exact Category.comp_id _
    change (((BCK).obj G).pointCentralizer (rationalPoints.map ((BCK).map a.inclusion)
      (rationalPoints.map (CommGroupScheme.groupHom (Iso.refl ((TCK).obj r.a.torus)).hom)
        (baseChangeSectionHom (algebraBaseMap F K) r.a.torus.toGrp r.t)))).IsRepresentedBy
      ((BCK).map a.inclusion)
    rw [ht, hi, rationalPoints_map_comp_iso]
    exact hb

end Langlands.Stabilization.Elliptic.GaloisTransfer
