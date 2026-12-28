import Langlands.Endoscopy.Rigid.QuotientTorusPairing
import Langlands.Endoscopy.Rigid.IntrinsicIndependenceStatement
import Langlands.Endoscopy.Rigid.ReductiveLattice
import Langlands.Endoscopy.Rigid.ReductiveQuotientProof
import Langlands.Endoscopy.Rigid.TorusObjectMultiple
import Langlands.GroupScheme.FppfQuotientComparison
import Langlands.GroupScheme.FppfHomDescent
import Langlands.GroupScheme.AlgebraicFundamentalGroupWeyl
import Langlands.Endoscopy.TransferFactor.TorusTransportWeyl

/-! # Quotients and transported refinements for the rigid factor -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Intrinsic

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Langlands.Endoscopy.TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {X Y : TorusObject F}

section Quotients

variable [CharZero F]

/-- The kernel maps agree under conjugation since the common band is central. -/
theorem bandSquare {Z G : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ G}
    (hz : IsCentral z) (hX : X.IsValid K) (e : X.Z ≅ Z) (e' : Y.Z ≅ Z)
    {i : X.S.toGrp ⟶ G} {i' : Y.S.toGrp ⟶ G} (hi' : IsMaximalTorus i')
    (h : X.z ≫ i = e.hom ≫ z) (h' : Y.z ≫ i' = e'.hom ≫ z)
    (φ : X.S ⟶ Y.S) (x : affinePoints G (CommAlgCat.of F K))
    (hφ : ∀ t : affinePoints X.S.toGrp (CommAlgCat.of F K),
      affinePointsTarget _ i' (CommAlgCat.of F K)
        (affinePointsTarget _ (CommGroupScheme.groupHom φ) (CommAlgCat.of F K) t) =
          x * affinePointsTarget _ i (CommAlgCat.of F K) t * x⁻¹) :
    X.z ≫ CommGroupScheme.groupHom φ = (e.hom ≫ e'.inv) ≫ Y.z := by
  have := IsAlgClosure.isAlgClosed (R := F) (K := K)
  have := hX.finite
  have := hi'.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsClosedImmersion i'.hom.hom.left := hi'.2.1
  have : Mono i'.hom.hom := Over.mono_of_mono_left _
  apply Grp.hom_ext
  apply hom_ext_of_affinePoints K
  intro a
  apply (cancel_mono i'.hom.hom).mp
  have he : ((e.hom ≫ e'.inv) ≫ Y.z) ≫ i' = X.z ≫ i := by
    rw [Category.assoc, h', Category.assoc, Iso.inv_hom_id_assoc, h]
  conv_rhs => rw [Category.assoc, ← Grp.comp_hom_hom, he]
  let t := affinePointsTarget _ X.z (CommAlgCat.of F K) a
  change affinePointsTarget _ i' (CommAlgCat.of F K)
      (affinePointsTarget _ (CommGroupScheme.groupHom φ) (CommAlgCat.of F K) t) =
    affinePointsTarget _ i (CommAlgCat.of F K) t
  have hm : affinePointsTarget _ i (CommAlgCat.of F K) t ∈ pointSubgroup K z := by
    refine ⟨affinePointsTarget _ e.hom (CommAlgCat.of F K) a, ?_⟩
    change a ≫ (e.hom ≫ z).hom.hom = a ≫ (X.z ≫ i).hom.hom
    rw [h]
  rw [hφ, Subgroup.mem_center_iff.mp (pointSubgroup_le_center hz hm) x, mul_inv_cancel_right]

/-- Descend a morphism respecting the kernels to the quotient tori. -/
theorem descend (hX : X.IsValid K) (hY : Y.IsValid K) (φ : X.S ⟶ Y.S) (a : X.Z ⟶ Y.Z)
    (h : X.z ≫ CommGroupScheme.groupHom φ = a ≫ Y.z) :
    ∃ b : X.Sbar ⟶ Y.Sbar, X.q ≫ b = φ ≫ Y.q := by
  let q := CommGroupScheme.groupHom X.q
  let r := CommGroupScheme.groupHom Y.q
  have hx : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range X.z) q :=
    hX.reductiveObject_valid.isFppfQuotient
  have hy : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range Y.z) r :=
    hY.reductiveObject_valid.isFppfQuotient
  have hk : kernelι q ≫ (CommGroupScheme.groupHom φ ≫ r) = 0 := by
    apply Grp.hom_ext
    have hm : (kernelι q).hom.hom ∈ (SubgroupFunctor.range X.z).carrier (kernel q).X := by
      rw [← hx.2.2.2]
      exact SubgroupFunctor.mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩
    obtain ⟨a₀, ha⟩ := SubgroupFunctor.mem_range.mp hm
    change (kernelι q).hom.hom ≫ (CommGroupScheme.groupHom φ ≫ r).hom.hom = 1
    rw [← ha, Grp.comp_hom_hom, ← Category.assoc, Category.assoc a₀,
      ← Grp.comp_hom_hom, h]
    apply (mem_range_kernelι_iff r _).mp
    rw [hy.2.2.2]
    exact SubgroupFunctor.mem_range.mpr ⟨a₀ ≫ a.hom.hom, Category.assoc _ _ _⟩
  have := hx.1
  have := hx.2.1
  have := hx.2.2.1
  exact ⟨Additive.ofMul (FppfHomDescent.hom q _ hk),
    Additive.toMul.injective (FppfHomDescent.fac q _ hk)⟩

theorem cancelQuotient (hX : X.IsValid K) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {a b : X.Sbar ⟶ T} (h : X.q ≫ a = X.q ≫ b) : a = b := by
  apply Additive.toMul.injective
  apply FppfQuotientComparison.hom_ext hX.reductiveObject_valid.isFppfQuotient
  exact congrArg CommGroupScheme.groupHom h

/-- Descent in both directions gives an isomorphism of quotient tori. -/
theorem descendIso (hX : X.IsValid K) (hY : Y.IsValid K) (φ : X.S ≅ Y.S) (a : X.Z ≅ Y.Z)
    (h : X.z ≫ CommGroupScheme.groupHom φ.hom = a.hom ≫ Y.z) :
    ∃ b : X.Sbar ≅ Y.Sbar, X.q ≫ b.hom = φ.hom ≫ Y.q := by
  obtain ⟨b, hb⟩ := descend hX hY φ.hom a.hom h
  have h' : Y.z ≫ CommGroupScheme.groupHom φ.inv = a.inv ≫ X.z := by
    apply (cancel_epi a.hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← h, Category.assoc,
      ← groupHom_comp_groupHom, Iso.hom_inv_id]
    exact Category.comp_id _
  obtain ⟨c, hc⟩ := descend hY hX φ.inv a.inv h'
  refine ⟨⟨b, c, cancelQuotient hX ?_, cancelQuotient hY ?_⟩, hb⟩
  · rw [← Category.assoc, hb, Category.assoc, hc, Iso.hom_inv_id_assoc, Category.comp_id]
  · rw [← Category.assoc, hc, Category.assoc, hb, Iso.inv_hom_id_assoc, Category.comp_id]

end Quotients

/-- Cancel first the quotient and then the given admissible isomorphism. -/
theorem barSquare [CharZero F] (hX : X.IsValid K)
    {H B : GroupScheme (Spec (CommRingCat.of F))} {q : H ⟶ B}
    {U U' : CommGroupScheme (Spec (CommRingCat.of F))} {j : U.toGrp ⟶ H} {j' : U'.toGrp ⟶ H}
    {f : U ⟶ X.S} [IsIso f] {f' : U' ⟶ Y.S}
    {r : X.Sbar.toGrp ⟶ B} {r' : Y.Sbar.toGrp ⟶ B}
    (h : CommGroupScheme.groupHom (f ≫ X.q) ≫ r = j ≫ q)
    (h' : CommGroupScheme.groupHom (f' ≫ Y.q) ≫ r' = j' ≫ q)
    {φ : X.S ⟶ Y.S} {ψ : U ⟶ U'} (hφ : f ≫ φ = ψ ≫ f')
    (hψ : CommGroupScheme.groupHom ψ ≫ j' = j)
    {b : X.Sbar ⟶ Y.Sbar} (hb : X.q ≫ b = φ ≫ Y.q) :
    CommGroupScheme.groupHom b ≫ r' = r := by
  have hx : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range X.z) (CommGroupScheme.groupHom X.q) :=
    hX.reductiveObject_valid.isFppfQuotient
  apply FppfQuotientComparison.hom_ext hx
  apply (cancel_epi (CommGroupScheme.groupIso (asIso f)).hom).mp
  change CommGroupScheme.groupHom (f ≫ X.q ≫ b) ≫ r' = CommGroupScheme.groupHom (f ≫ X.q) ≫ r
  rw [h, hb, ← Category.assoc, hφ, Category.assoc, groupHom_comp_groupHom, Category.assoc,
    h', ← Category.assoc, hψ]

/-- The two projections agree on corresponding cocharacters. The discrepancy in the
chosen presentation is a normalizer acting trivially modulo the coroot image. -/
theorem projection_eq {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    {hH : IsConnectedReductive H} {S S' : CommGroupScheme (Spec (CommRingCat.of F))}
    {r : S.toGrp ⟶ H} {r' : S'.toGrp ⟶ H} (b : S ≅ S')
    (hb : CommGroupScheme.groupHom b.hom ≫ r' = r)
    {p : Ylat F K S →ₗ[ℤ] fundamentalGroup F H K hH}
    {p' : Ylat F K S' →ₗ[ℤ] fundamentalGroup F H K hH}
    (hp : IsTorusProjection hH r p) (hp' : IsTorusProjection hH r' p') (y : Ylat F K S) :
    p' (latticeMap b.hom y) = p y := by
  obtain ⟨g, e, he, h₁⟩ := hp
  obtain ⟨g', e', he', h₂⟩ := hp'
  let c := chosenChoice F H hH
  let B := GroupScheme.baseChange (algebraBaseMap F K)
  let C := CommGroupScheme.baseChange (algebraBaseMap F K)
  let σ := e.symm ≪≫ C.mapIso b ≪≫ e'
  have hbi : CommGroupScheme.groupHom (C.map b.hom) ≫ B.map r' = B.map r := by
    rw [← hb, Functor.map_comp]
    rfl
  have hinv : B.map c.inclusion ≫ ((B.obj H).innerIso g⁻¹).hom =
      CommGroupScheme.groupHom e.inv ≫ B.map r :=
    (groupHom_inv_comp_eq_of_comp_eq e (B.map c.inclusion) (B.map r) g he.symm).symm
  have hn : c.IsConjugationComparison K c (g' * g⁻¹) σ := by
    change B.map c.inclusion ≫ ((B.obj H).innerIso (g' * g⁻¹)).hom =
      CommGroupScheme.groupHom (e.inv ≫ C.map b.hom ≫ e'.hom) ≫ B.map c.inclusion
    rw [innerIso_mul_hom, ← Category.assoc, hinv, groupHom_comp_groupHom,
      groupHom_comp_groupHom, Category.assoc, Category.assoc, Category.assoc,
      ← he', ← Category.assoc (CommGroupScheme.groupHom (C.map b.hom)), hbi]
  have hm := hn.sub_mem_corootImage hH (y ≫ e.hom)
  have heq : (y ≫ e.hom) ≫ σ.hom = latticeMap b.hom y ≫ e'.hom := by
    change (y ≫ e.hom) ≫ e.inv ≫ C.map b.hom ≫ e'.hom = (y ≫ C.map b.hom) ≫ e'.hom
    rw [Category.assoc, Iso.hom_inv_id_assoc, Category.assoc]
  rw [heq] at hm
  rw [h₂, h₁]
  exact (Submodule.Quotient.eq _).mpr hm

/-- Naturality of the pairing for two transports of one refined element. -/
theorem pairing_eq {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    {W : UExtension F K} {iotaT : TorusFamily W} (hi : IsKalethaTorusFamily inv W iotaT)
    (hX : X.IsValid K) (hY : Y.IsValid K)
    {H : ReductiveObject F} [IsAffineHom H.Gbar.X.hom] {hH : H.IsValid K} {s : ReductiveDualPlus hH}
    {r : X.Sbar.toGrp ⟶ H.Gbar} {r' : Y.Sbar.toGrp ⟶ H.Gbar}
    {sX : TorusDualPlus (K := K) X} {sY : TorusDualPlus (K := K) Y}
    (hs : IsTransportedRefinement hH s X r sX) (hs' : IsTransportedRefinement hH s Y r' sY)
    (φ : X.S ⟶ Y.S) (b : X.Sbar ≅ Y.Sbar) (a : X.Z ⟶ Y.Z)
    (hz : X.z ≫ CommGroupScheme.groupHom φ = a ≫ Y.z) (hb : X.q ≫ b.hom = φ ≫ Y.q)
    (hr : CommGroupScheme.groupHom b.hom ≫ r' = r) (c : SchemeRigidH1 W X.z) :
    torusPairing iotaT Y hY (schemeMap W X.z Y.z (CommGroupScheme.groupHom φ) a hz c) sY =
      torusPairing iotaT X hX c sX := by
  obtain ⟨p, hp, h₁⟩ := hs
  obtain ⟨p', hp', h₂⟩ := hs'
  let y := (iotaT X hX).symm c
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ y.val
  have hv' : YbarPlus.mk X.q v = y.val := hv
  let y' : YbarPlusTor (K := K) Y.q :=
    ⟨_, ybarPlus_mk_latticeMap_mem_torsion_of_comm (X := X) (X' := Y) φ b.hom hb
      (ybar := v) (by rw [hv']; exact y.property)⟩
  have hn := hi.natural X Y hX hY φ b.hom a hz hb y y' v hv' rfl
  dsimp only [y] at hn
  rw [Equiv.apply_symm_apply] at hn
  rw [← hn, torusPairing, torusPairing, Equiv.symm_apply_apply]
  change sY (Multiplicative.ofAdd (YbarPlus.mk Y.q (latticeMap b.hom v))) =
    sX (Multiplicative.ofAdd y.val)
  rw [← hv', h₁, h₂, projection_eq b hr hp hp']

end Langlands.Endoscopy.Rigid.Intrinsic
