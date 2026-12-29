import Langlands.Endoscopy.Nonstandard.LaurentExtension
import Langlands.Endoscopy.Nonstandard.PairedFrameProof
import Langlands.Endoscopy.Weighted.LocalLieFamilyProof
import Langlands.Endoscopy.Weighted.TameStage
import Langlands.BruhatTits.IntegralModels.UnramifiedTorusIwahoriModelAssembly
import Langlands.Ngo.Local.DiscFrame
import Langlands.Ngo.PointedTranslation

/-! # Integral extension and generic regularity in a toral frame -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures

open Weighted Langlands.Ngo Langlands.Ngo.Nonstandard
open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open Langlands.LocalGalois.Separable
open scoped ValuativeRel
open ToralTwist

set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] LocalField.Laurent.valuativeRel laurentAlgebra laurentSepAlgebra

namespace LaurentExtension

variable {D : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] {σ : Γ →* D.datum.Aut}

section Regular
variable {k : Type} [Field k]
local notation "F" => LaurentSeries k
local notation "K" => SeparableClosure (LaurentSeries k)

theorem regular {P : EtaleRightTorsor (Spec (CommRingCat.of ↥𝒪[F])) Γ}
    (q : P.F.obj (op (geometricTest (laurentPoint k) K)))
    (M : ToralTwist (Spec.algebraMap k ↥𝒪[F]) P σ)
    (X : ToralPoint D K) (hX : ToralRegular X)
    (c : Over.mk (laurentPoint k) ⟶ M.base.bundle)
    (hc : M.space.chart q (toralPointMorphism X) ≫ M.cover =
      geometricProjection (laurentPoint k) K ≫ c) :
    c.left ⁻¹ᵁ M.regular = ⊤ := by
  have h : (geometricProjection (laurentPoint k) K ≫ c).left ⁻¹ᵁ M.regular = ⊤ := by
    rw [← hc, M.cover_chart, M.regular_chart]
    change (((toralPointMorphism X).left ≫ Limits.pullback.lift _ _ _) ≫
      Limits.pullback.fst _ _) ⁻¹ᵁ _ = _
    rw [Category.assoc, Limits.pullback.lift_fst, ← Category.assoc, toralPointMorphism_fst]
    change PrimeSpectrum.basicOpen (toralPointAlgHom X (rootDiscriminant k D.datum).val) = ⊤
    let := Fintype.ofFinite D.I
    rw [rootDiscriminant_val, map_prod]
    have hu : IsUnit (∏ i, toralPointAlgHom X (toralLinear k (D.datum.root i))) := by
      apply isUnit_iff_ne_zero.mpr
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      rw [toralPointAlgHom_linear]
      exact hX i
    apply top_unique
    intro p _ hp
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hp hu)
  apply top_unique
  intro p _
  have e : p = (geometricProjection (laurentPoint k) K).left (IsLocalRing.closedPoint K) :=
    Subsingleton.elim (α := PrimeSpectrum F) _ _
  rw [e]
  exact (show IsLocalRing.closedPoint K ∈ (geometricProjection (laurentPoint k) K ≫ c).left ⁻¹ᵁ
    M.regular by rw [h]; trivial)

end Regular

open _root_.CategoryTheory.Limits

private theorem liftClosed {L R : Type} [Field L] [CommRing R] {U : Scheme.{0}} (p : U ⟶ Spec (CommRingCat.of R))
    [Etale p] [IsSepClosed L] (a : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of R))
    (z : U) (hz : p z = a (IsLocalRing.closedPoint L)) :
    ∃ b : Spec (CommRingCat.of L) ⟶ U, b ≫ p = a := by
  let T := Over.mk (pullback.snd p a)
  have : Etale T.hom := inferInstanceAs (Etale (pullback.snd p a))
  have : Nonempty T.left := by
    obtain ⟨t, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := a) z
      (IsLocalRing.closedPoint L) hz
    exact ⟨t⟩
  obtain ⟨F, _, _, _, _, ⟨y⟩⟩ :=
    Langlands.AlgebraicGeometry.AlgebraicSpace.GaloisChartPoint.exists_separable_point T
  let j : F →ₐ[L] L := IsSepClosed.lift
  let b := Spec.map (CommRingCat.ofHom j.toRingHom) ≫ y.left
  have hy : y.left ≫ pullback.snd p a = Spec.map (CommRingCat.ofHom (algebraMap L F)) := Over.w y
  have hb : b ≫ pullback.snd p a = 𝟙 _ := by
    unfold b
    rw [Category.assoc, hy, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    exact j.commutes x
  exact ⟨b ≫ pullback.fst p a, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hb, Category.id_comp]⟩

/-- A frame on a strictly local test scheme, obtained by splitting a member
of an étale trivializing cover at the closed point. -/
theorem frame {S : Scheme.{0}} (P : EtaleRightTorsor S Γ)
    {R : Type} [CommRing R] [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)]
    (r : Spec (CommRingCat.of R) ⟶ S) : Nonempty (P.F.obj (op (Over.mk r))) := by
  let L := IsLocalRing.ResidueField R
  let a := Spec.algebraMap R L
  obtain ⟨𝒰, h⟩ := P.locally_nonempty
  let 𝒱 : Scheme.Cover.{0} (Scheme.precoverage @Etale) (Spec (CommRingCat.of R)) := 𝒰.pullback₁ r
  obtain ⟨i, z, hz⟩ := 𝒱.exists_eq (a (IsLocalRing.closedPoint L))
  have : Etale (𝒱.f i) := 𝒱.map_prop i
  obtain ⟨b, hb⟩ := liftClosed (𝒱.f i) a z hz
  have hs : Function.Surjective (algebraMap R L) := IsLocalRing.residue_surjective
  obtain ⟨s, hσ, -⟩ := Langlands.CommutativeAlgebra.HenselianSections.exists_section_of_smooth_of_surjective
    hs (𝒱.f i) b hb
  let v : Over.mk r ⟶ Over.mk (𝒰.f i) := Over.homMk (s ≫ 𝒰.pullbackHom r i) (by
    change (s ≫ 𝒰.pullbackHom r i) ≫ 𝒰.f i = r
    rw [Category.assoc, 𝒰.pullbackHom_map r i, ← Category.assoc]
    exact (congrArg (· ≫ r) hσ).trans (Category.id_comp _))
  exact (h i).map (P.F.map v.op)

section LocalField

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
local notation "K" => SeparableClosure F
local notation "T" => Over.mk (Spec.map (CommRingCat.ofHom (integerToSepClosure F)))

/-- The generic fibre map over the valuation ring. -/
def inclusion : geometricTest (Spec.algebraMap ↥𝒪[F] F) K ⟶ T :=
  Over.homMk (Spec.map (CommRingCat.ofHom (sepClosureIntegers F).subtype)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl)

theorem extendFrame (P : EtaleRightTorsor (Spec (CommRingCat.of ↥𝒪[F])) Γ)
    (q : P.F.obj (op (geometricTest (Spec.algebraMap ↥𝒪[F] F) K))) :
    ∃ s : P.F.obj (op T), P.F.map (inclusion F).op s = q := by
  obtain ⟨-, hH, hS⟩ := Langlands.BruhatTits.IntegralModels.fixedFieldIntegers_strictHenselian F
  let r := Spec.map (CommRingCat.ofHom (integerToFixedField F))
  let w : T ⟶ Over.mk r := Over.homMk (Spec.map (CommRingCat.ofHom (fixedFieldIntegerInclusion F))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl)
  let s := P.F.map w.op (frame P r).some
  let : Nonempty (geometricTest (Spec.algebraMap ↥𝒪[F] F) K).left := inferInstanceAs (Nonempty (PrimeSpectrum K))
  let : Subsingleton (geometricTest (Spec.algebraMap ↥𝒪[F] F) K).left := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  obtain ⟨d, hd, -⟩ := P.existsUnique_const (P.F.map (inclusion F).op s) q
  refine ⟨P.act s (LocallyConstant.const _ d), ?_⟩
  rw [P.restrict_act]
  exact hd

private theorem integral_of_map (x : F) (h : algebraMap F K x ∈ sepClosureIntegers F) : x ∈ 𝒪[F] := by
  rw [Valuation.mem_integer_iff, ← map_one (ValuativeRel.valuation F),
    (sepClosureValuation_extends F).val_isEquiv_comap]
  change sepClosureValuation F (algebraMap F K x) ≤ sepClosureValuation F (algebraMap F K 1)
  rw [map_one, map_one]
  exact h

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem cancel_generic {g h : Spec (CommRingCat.of ↥𝒪[F]) ⟶ Spec (CommRingCat.of ↥𝒪[F])}
    (e : (Spec.algebraMap ↥𝒪[F] F) ≫ g = (Spec.algebraMap ↥𝒪[F] F) ≫ h) : g = h := by
  let a := Spec.preimage g
  let b := Spec.preimage h
  have he : Spec.map (a ≫ CommRingCat.ofHom (algebraMap ↥𝒪[F] F)) =
      Spec.map (b ≫ CommRingCat.ofHom (algebraMap ↥𝒪[F] F)) := by
    rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
    exact e
  have hab : a = b := by
    ext x
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective he)) x
  exact (Spec.map_preimage g).symm.trans ((congrArg Spec.map hab).trans (Spec.map_preimage h))

/-- Descent of bounded coordinates on an affine scheme. -/
theorem descend {B : Over (Spec (CommRingCat.of ↥𝒪[F]))} [IsAffineHom B.hom]
    (c : Over.mk (Spec.algebraMap ↥𝒪[F] F) ⟶ B) (d : T ⟶ B)
    (h : geometricProjection (Spec.algebraMap ↥𝒪[F] F) K ≫ c = inclusion F ≫ d) :
    ∃ s : Over.mk (𝟙 (Spec (CommRingCat.of ↥𝒪[F]))) ⟶ B, c.left = (Spec.algebraMap ↥𝒪[F] F) ≫ s.left := by
  have : IsAffine B.left := isAffine_of_isAffineHom B.hom
  let a := Spec.preimage (c.left ≫ B.left.isoSpec.hom)
  let b := Spec.preimage (d.left ≫ B.left.isoSpec.hom)
  have he : Spec.map (a ≫ CommRingCat.ofHom (algebraMap F K)) =
      Spec.map (b ≫ CommRingCat.ofHom (sepClosureIntegers F).subtype) := by
    rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage,
      ← Category.assoc, ← Category.assoc]
    apply congrArg (· ≫ B.left.isoSpec.hom)
    have h' := congrArg CommaMorphism.left h
    exact h'
  have ha (x) : a.hom x ∈ 𝒪[F] := by
    apply integral_of_map
    have hx : algebraMap F K (a.hom x) = (b.hom x : K) :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective he)) x
    rw [hx]
    exact (b.hom x).property
  let a₀ := CommRingCat.ofHom (a.hom.codRestrict 𝒪[F] ha)
  let s := Spec.map a₀ ≫ B.left.isoSpec.inv
  have hs : c.left = (Spec.algebraMap ↥𝒪[F] F) ≫ s := by
    change c.left = Spec.map (CommRingCat.ofHom (algebraMap ↥𝒪[F] F)) ≫ Spec.map a₀ ≫ _
    rw [← Category.assoc, ← Spec.map_comp, show a₀ ≫ CommRingCat.ofHom (algebraMap ↥𝒪[F] F) = a from rfl, Spec.map_preimage,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hw : s ≫ B.hom = 𝟙 _ := by
    apply cancel_generic F
    rw [← Category.assoc, ← hs, Over.w, Category.comp_id]
    rfl
  exact ⟨Over.homMk s hw, hs⟩

end LocalField

private theorem factorEval {k K : Type} [Field k] [Field K] [Algebra k K]
    (R : ValuationSubring K) (g : k →+* R) (hg : R.subtype.comp g = algebraMap k K)
    (X : ToralPoint D K) (hX : ∀ x, X x ∈ R) (f : toralAlgebra k D.X →ₐ[k] K)
    (hf : ∀ x, f (toralLinear k x) = X x) :
    ∃ φ : toralAlgebra k D.X →+* R, φ.comp (algebraMap k _) = g ∧ R.subtype.comp φ = f.toRingHom := by
  let : Algebra k ↥R := g.toAlgebra
  let j : ↥R →ₐ[k] K := { R.subtype with commutes' := DFunLike.congr_fun hg }
  let Y : D.X →ₗ[ℤ] ↥R := {
    toFun := fun x => ⟨X x, hX x⟩
    map_add' := fun x y => Subtype.ext (map_add X x y)
    map_smul' := fun n x => Subtype.ext (map_smul X n x) }
  let φ : toralAlgebra k D.X →ₐ[k] ↥R := SymmetricAlgebra.lift (LinearMap.liftBaseChange k Y)
  have hj : j.comp φ = f := by
    apply toralAlgHom_ext
    intro x
    have hx : φ (toralLinear k x) = Y x := by simp [φ, toralLinear]
    rw [AlgHom.comp_apply, hx, hf]
    rfl
  exact ⟨φ.toRingHom, φ.comp_algebraMap, congrArg AlgHom.toRingHom hj⟩

private theorem extendInPullback {A S : Scheme.{0}} {v : S ⟶ A}
    {B : Over A} {T U : Over S} (i : U ⟶ T) (x : U ⟶ (Over.pullback v).obj B)
    (y : T.left ⟶ B.left) (hy : y ≫ B.hom = T.hom ≫ v)
    (hx : i.left ≫ y = x.left ≫ pullback.fst B.hom v) :
    ∃ z : T ⟶ (Over.pullback v).obj B, i ≫ z = x := by
  let z : T ⟶ (Over.pullback v).obj B :=
    Over.homMk (pullback.lift y T.hom hy) (pullback.lift_snd _ _ _)
  refine ⟨z, ?_⟩
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change (i.left ≫ pullback.lift y T.hom hy) ≫ _ = _
    rw [Category.assoc, pullback.lift_fst, hx]
  · exact (Over.w (i ≫ z)).trans (Over.w x).symm

private theorem extendEval {k K O : Type} [Field k] [Field K] [CommRing O]
    [Algebra k O] [Algebra k K] (R : ValuationSubring K) (u : O →+* R)
    (hu : R.subtype.comp (u.comp (algebraMap k O)) = algebraMap k K)
    (r : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of O))
    (i : Over.mk r ⟶ Over.mk (Spec.map (CommRingCat.ofHom u)))
    (hi : i.left = Spec.map (CommRingCat.ofHom R.subtype))
    (X : ToralPoint D K) (hX : ∀ x, X x ∈ R) (f : toralAlgebra k D.X →ₐ[k] K)
    (hf : ∀ x, f (toralLinear k x) = X x)
    (x : Over.mk r ⟶ (Over.pullback (Spec.algebraMap k O)).obj (toralSpace k D.X))
    (hx : x.left ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom f.toRingHom)) :
    ∃ z : Over.mk (Spec.map (CommRingCat.ofHom u)) ⟶
      (Over.pullback (Spec.algebraMap k O)).obj (toralSpace k D.X), i ≫ z = x := by
  obtain ⟨φ, hφ, hj⟩ := factorEval R _ hu X hX f hf
  apply extendInPullback i x (Spec.map (CommRingCat.ofHom φ))
  · change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (toralAlgebra k D.X))) =
      Spec.map (CommRingCat.ofHom u) ≫ Spec.map (CommRingCat.ofHom (algebraMap k O))
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun g => Spec.map (CommRingCat.ofHom g)) hφ
  · rw [hi, hx, ← Spec.map_comp]
    exact congrArg (fun g => Spec.map (CommRingCat.ofHom g)) hj

section Bounded
variable {k F : Type} [Field k] [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Algebra k ↥𝒪[F]] [Algebra k (SeparableClosure F)]
local notation "K" => SeparableClosure F
local notation "T" => Over.mk (Spec.map (CommRingCat.ofHom (integerToSepClosure F)))

private theorem extendLocal
    (h : ∀ a : k, algebraMap F K (algebraMap ↥𝒪[F] F (algebraMap k ↥𝒪[F] a)) = algebraMap k K a)
    (X : ToralPoint D K) (hX : ∀ x, X x ∈ sepClosureIntegers F) (f : toralAlgebra k D.X →ₐ[k] K)
    (hf : ∀ x, f (toralLinear k x) = X x)
    (x : geometricTest (Spec.algebraMap ↥𝒪[F] F) K ⟶
      (Over.pullback (Spec.algebraMap k ↥𝒪[F])).obj (toralSpace k D.X))
    (hx : x.left ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom f.toRingHom)) :
    ∃ z : T ⟶ (Over.pullback (Spec.algebraMap k ↥𝒪[F])).obj (toralSpace k D.X),
      inclusion F ≫ z = x := by
  have hu : (sepClosureIntegers F).subtype.comp ((integerToSepClosure F).comp (algebraMap k ↥𝒪[F])) =
      algebraMap k K := by
    apply RingHom.ext
    intro a
    exact (coe_integerToSepClosure F (algebraMap k ↥𝒪[F] a)).trans (h a)
  exact extendEval (sepClosureIntegers F) (integerToSepClosure F) hu
    (geometricTest (Spec.algebraMap ↥𝒪[F] F) K).hom (inclusion F) rfl X hX f hf x hx

end Bounded

section Coordinates
variable {k : Type} [Field k] [Finite k]
local notation "F" => LaurentSeries k
local notation "K" => SeparableClosure (LaurentSeries k)
local notation "R" => sepClosureIntegers (LaurentSeries k)
local notation "T" => Over.mk (Spec.map (CommRingCat.ofHom (integerToSepClosure (LaurentSeries k))))

set_option maxHeartbeats 260000 in
theorem extendPoint (X : ToralPoint D K) (hX : ∀ x, X x ∈ R) :
    ∃ z : T ⟶ (Over.pullback (Spec.algebraMap k ↥𝒪[F])).obj (toralSpace k D.X),
      inclusion F ≫ z = toralPointMorphism X :=
  extendLocal (k := k) (fun _ => rfl) X hX
    (toralPointAlgHom X) (toralPointAlgHom_linear X) (toralPointMorphism X)
    (toralPointMorphism_fst X)

end Coordinates
end LaurentExtension

open LaurentExtension

set_option maxHeartbeats 280000 in
theorem laurentExtension : LaurentExtensionStatement := by
  intro D Γ _ _ σ k _ _ π P q M b X hx c hc
  refine ⟨regular q M X (toralRegular_of_toralOrbit b.val hx) c hc, ?_⟩
  have hX := (RegularParameter.integral_iff b.val hx).mp b.property
  obtain ⟨s, hs⟩ := extendFrame (LaurentSeries k) P q
  obtain ⟨z, hz⟩ := extendPoint X fun x => (mem_sepClosureIntegers_iff_addValuation _).mpr (hX x)
  have : IsAffineHom M.base.bundle.hom := M.affineBase
  apply descend (LaurentSeries k) c (M.space.chart s z ≫ M.cover)
  rw [← Category.assoc, ← M.space.naturality, hs, hz]
  exact hc.symm

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures
