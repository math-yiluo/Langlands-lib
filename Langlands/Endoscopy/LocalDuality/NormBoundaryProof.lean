import Langlands.Endoscopy.LocalDuality.NormBoundary
import Langlands.ClassFieldTheory.Global.TensorUnitNorm
import Langlands.GroupScheme.GaloisCocycleFiniteRecovery
import Langlands.GroupScheme.Rational.NormOneTorsionAffinePoints

/-! # The norm boundary isomorphism for a finite extension -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Endoscopy.LocalDuality

open TwistedConjugacy StableOrbit

universe u v w

namespace NormBoundary

section Connecting

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
  {A B : Type v} [CommGroup A] [CommGroup B]
  {C D : Type w} [CommGroup C] [CommGroup D]
  [MulDistribMulAction Γ A] [MulDistribMulAction Γ B] [MulDistribMulAction Γ C]
  (i : A →* B) (n : B →* C) (j : D →* C)

private def Graph (x : D) (c : LocallyConstantH1 Γ A) : Prop :=
  ∃ b : B, n b = j x ∧ ∃ z : Cocycle Γ A, IsLocallyConstant z.val ∧
    Quotient.mk _ z = c.val ∧ ∀ σ, i (z.val σ) = b⁻¹ * σ • b

variable (hi : Function.Injective i) (hiσ : ∀ (σ : Γ) a, i (σ • a) = σ • i a)
  (hnσ : ∀ (σ : Γ) b, n (σ • b) = σ • n b)
  (hex : ∀ b, n b = 1 ↔ b ∈ i.range)
  (hlc : ∀ b : B, IsLocallyConstant (fun σ : Γ => σ • b))
  (hj : ∀ x, ∀ σ : Γ, σ • j x = j x)
  (honto : ∀ y : C, (∀ σ : Γ, σ • y = y) → ∃ x, j x = y)
  (hlift : ∀ x, ∃ b, n b = j x)

include hi hiσ hnσ hex hlc hj in
private theorem cocycle_of_lift (x : D) (b : B) (hb : n b = j x) :
    ∃ z : Cocycle Γ A, IsLocallyConstant z.val ∧ ∀ σ, i (z.val σ) = b⁻¹ * σ • b := by
  have hm (σ : Γ) : b⁻¹ * σ • b ∈ i.range := by
    rw [← hex, map_mul, map_inv, hnσ, hb, hj, inv_mul_cancel]
  choose d hd using hm
  let z : Cocycle Γ A := ⟨d, fun σ τ => hi (by
    rw [map_mul, hiσ, hd, hd, hd, smul_mul', smul_inv', mul_smul]
    group)⟩
  have he : z.val = (fun t => Function.invFun i (b⁻¹ * t)) ∘ (fun σ : Γ => σ • b) := by
    funext σ
    rw [Function.comp_apply, ← hd]
    exact (Function.leftInverse_invFun hi _).symm
  have hz : IsLocallyConstant z.val := he.symm ▸ (hlc b).comp _
  exact ⟨z, hz, hd⟩

omit [MulDistribMulAction Γ C] in
include hi hiσ hex in
private theorem graph_unique {x : D} {c c' : LocallyConstantH1 Γ A}
    (hc : Graph i n j x c) (hc' : Graph i n j x c') : c = c' := by
  obtain ⟨b, hb, z, _, hz, he⟩ := hc
  obtain ⟨b', hb', z', _, hz', he'⟩ := hc'
  have hm : b⁻¹ * b' ∈ i.range := by
    rw [← hex, map_mul, map_inv, hb, hb', inv_mul_cancel]
  obtain ⟨a, ha⟩ := hm
  apply Subtype.ext
  rw [← hz, ← hz']
  apply Quotient.sound
  refine ⟨a, fun σ => hi ?_⟩
  rw [he', map_mul, map_mul, map_inv, hiσ, ha, he, smul_mul', smul_inv']
  group

omit [MulDistribMulAction Γ C] in
private theorem graph_mul {x y : D} {c d : LocallyConstantH1 Γ A}
    (hc : Graph i n j x c) (hd : Graph i n j y d) : Graph i n j (x * y) (c * d) := by
  obtain ⟨a, ha, z, hzc, hz, he⟩ := hc
  obtain ⟨b, hb, t, htc, ht, hf⟩ := hd
  have h : lcClass z hzc = c := Subtype.ext hz
  have h' : lcClass t htc = d := Subtype.ext ht
  rw [← h, ← h']
  refine ⟨a * b, by rw [map_mul, ha, hb, map_mul], mulCocycle z t, hzc.mul htc, rfl, fun σ => ?_⟩
  change i (z.val σ * t.val σ) = _
  rw [map_mul, he, hf, mul_inv, smul_mul']
  ac_rfl

omit [MulDistribMulAction Γ C] in
include hiσ hex in
private theorem graph_one (x : D) : Graph i n j x (1 : LocallyConstantH1 Γ A) ↔
    ∃ b : B, (∀ σ : Γ, σ • b = b) ∧ n b = j x := by
  constructor
  · rintro ⟨b, hb, z, _, hz, he⟩
    obtain ⟨a, ha⟩ := Quotient.exact hz.symm
    refine ⟨b / i a, fun σ => ?_, ?_⟩
    · have h := congrArg i (ha σ)
      change i (z.val σ) = i (a⁻¹ * 1 * σ • a) at h
      rw [he, mul_one, map_mul, map_inv, hiσ, inv_mul_eq_iff_eq_mul] at h
      rw [smul_div', h, ← mul_assoc, mul_div_cancel_right, div_eq_mul_inv]
    · rw [map_div, hb, (hex _).mpr ⟨a, rfl⟩, div_one]
  · rintro ⟨b, h, hb⟩
    exact ⟨b, hb, ⟨fun _ => 1, by simp⟩, IsLocallyConstant.const _, rfl, fun σ => by simp [h]⟩

include hi hiσ hnσ hex honto hlift in
private theorem comparison (R : Subgroup D)
    (hd : ∀ x b, n b = j x →
      ∃ z : Cocycle Γ A, IsLocallyConstant z.val ∧ ∀ σ, i (z.val σ) = b⁻¹ * σ • b)
    (hr : ∀ x, x ∈ R ↔ ∃ b : B, (∀ σ : Γ, σ • b = b) ∧ n b = j x)
    (hB : ∀ z : Cocycle Γ B, IsLocallyConstant z.val → ∃ b, ∀ σ, z.val σ = b⁻¹ * σ • b) :
    ∃! e : (D ⧸ R) ≃* LocallyConstantH1 Γ A,
      ∀ x c, e (QuotientGroup.mk x) = c ↔ Graph i n j x c := by
  have hgraph (x : D) : ∃ c : LocallyConstantH1 Γ A, Graph i n j x c := by
    obtain ⟨b, hb⟩ := hlift x
    obtain ⟨z, hz, he⟩ := hd x b hb
    exact ⟨lcClass z hz, b, hb, z, hz, rfl, he⟩
  choose f hf using hgraph
  let δ : D →* LocallyConstantH1 Γ A := MonoidHom.mk' f fun x y =>
    graph_unique i n j hi hiσ hex (hf _) (graph_mul i n j (hf x) (hf y))
  have hδ (x c) : δ x = c ↔ Graph i n j x c := by
    refine ⟨fun h => h ▸ (show Graph i n j x (δ x) from hf x), ?_⟩
    exact graph_unique i n j hi hiσ hex (hf x)
  have hk : R = δ.ker := by
    ext x
    rw [MonoidHom.mem_ker, hδ, graph_one i n j hiσ hex, hr]
  have hs : Function.Surjective δ := by
    intro c
    obtain ⟨z, hz, he⟩ := c.property
    obtain ⟨b, hb⟩ := hB (mapCocycle i hiσ z) (hz.comp i)
    have h : ∀ σ, i (z.val σ) = b⁻¹ * σ • b := hb
    have hfix (σ : Γ) : σ • n b = n b := by
      have hm := (hex _).mpr ⟨z.val σ, h σ⟩
      rw [map_mul, map_inv, hnσ, inv_mul_eq_one] at hm
      exact hm.symm
    obtain ⟨x, hx⟩ := honto _ hfix
    exact ⟨x, (hδ x c).mpr ⟨b, hx.symm, z, hz, he, h⟩⟩
  let e := (QuotientGroup.quotientMulEquivOfEq hk).trans
    (QuotientGroup.quotientKerEquivOfSurjective δ hs)
  refine ⟨e, hδ, fun e' he' => MulEquiv.ext fun q => ?_⟩
  induction q using QuotientGroup.induction_on with
  | H x => exact (he' x (δ x)).mpr (hf x)

end Connecting

open GroupScheme GaloisPoint GaloisPointComparison
open ClassFieldTheory.Global.TensorUnitShapiro Langlands.Algebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

section Points

variable (F E K : Type u) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  [Field K] [Algebra F K]

local notation "A" => CommRingCat.of F
local notation "R" => CommAlgCat.of F K
local notation "W" => WeilGm.groupScheme A E
local notation "T" => WeilGm.normOne A E
local notation "j" => affinePointsTarget T (WeilGm.normOneι A E) R
local notation "U" => WeilGm.affineUnitsEquiv A E R
local notation "N" => MonoidHom.comp (tensorNormUnits F E K) (MulEquiv.toMonoidHom U)
local notation "s" => Units.map (RingHom.toMonoidHom (algebraMap F K))

private theorem inc_injective : Function.Injective j := by
  intro x y h
  exact (cancel_mono (kernelι (WeilGm.norm A E)).hom.hom).mp h

private theorem inc_action (σ : Gal(K/F)) (x : (T).affinePoints R) :
    j (σ • x) = σ • j x := by
  change (_ ≫ x) ≫ (WeilGm.normOneι A E).hom.hom = _ ≫ x ≫ (WeilGm.normOneι A E).hom.hom
  rw [Category.assoc]

private theorem units_action (σ : Gal(K/F)) (x : (W).affinePoints R) :
    U (σ • x) = tensorAction F E K σ (U x) :=
  WeilGm.affineUnitsEquiv_naturality A E (CommAlgCat.ofHom σ.toAlgHom) x

private theorem norm_action (σ : Gal(K/F)) (x : (W).affinePoints R) : N (σ • x) = σ • N x := by
  change tensorNormUnits F E K (U (σ • x)) = _
  rw [units_action, tensorNormUnits_action]
  rfl

/-- The range of the kernel inclusion on geometric points in tensor coordinates. -/
theorem norm_eq_one_iff (w : (W).affinePoints R) :
    tensorNormUnits F E K (U w) = 1 ↔ w ∈ (j).range := by
  let X := (algSpec A).obj (Opposite.op R)
  let k := kernelPointsEquiv (WeilGm.norm A E) X
  have hnorm : Gm.affinePointsEquiv X.hom (w ≫ (WeilGm.norm A E).hom.hom) =
      tensorNormUnits F E K (U w) := WeilGm.norm_affineUnits R w
  rw [← hnorm, map_eq_one_iff _ (Gm.affinePointsEquiv X.hom).injective]
  constructor
  · intro h
    exact ⟨k.symm ⟨w, h⟩, congrArg Subtype.val (k.apply_symm_apply ⟨w, h⟩)⟩
  · rintro ⟨y, rfl⟩
    exact (k y).property

private theorem orbit_lc [Algebra.IsAlgebraic F K] (w : (W).affinePoints R) :
    IsLocallyConstant (fun σ : Gal(K/F) => σ • w) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have h (x : E ⊗[F] K) : ∀ᶠ τ in nhds σ,
      Algebra.TensorProduct.lTensor (S := E) E τ.toAlgHom x =
        Algebra.TensorProduct.lTensor (S := E) E σ.toAlgHom x := by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      have ho := (stabilizer_isOpen_of_isIntegral (K := F) b).preimage
        (show Continuous (fun τ : Gal(K/F) => σ⁻¹ * τ) from continuous_const.mul continuous_id)
      have hσ : σ ∈ (fun τ : Gal(K/F) => σ⁻¹ * τ) ⁻¹'
          (MulAction.stabilizer Gal(K/F) b : Set Gal(K/F)) := by simp
      filter_upwards [ho.mem_nhds hσ] with τ ht
      exact congrArg (fun y : K => a ⊗ₜ[F] y) (σ.symm_apply_eq.mp ht)
    | add x y hx hy =>
      filter_upwards [hx, hy] with τ ht hu
      rw [map_add, map_add, ht, hu]
  filter_upwards [h (U w : E ⊗[F] K)] with τ ht
  apply (U).injective
  rw [units_action, units_action]
  exact Units.ext ht

/-- A specified lift of a rational scalar gives a locally constant cocycle in the
actual norm kernel, with its image prescribed at every automorphism. -/
theorem exists_cocycle [IsSepClosure F K] (t : Fˣ) (w : (W).affinePoints R)
    (hw : tensorNormUnits F E K (U w) = s t) :
    ∃ z : Cocycle Gal(K/F) ((T).affinePoints R), IsLocallyConstant z.val ∧
      ∀ σ, j (z.val σ) = w⁻¹ * σ • w := by
  let := (WeilGm.commGroupScheme A E).comm
  let := (WeilGm.normOneCommGroupScheme A E).comm
  refine cocycle_of_lift (Γ := Gal(K/F)) («A» := (T).affinePoints R) (B := (W).affinePoints R)
    (C := Kˣ) (D := Fˣ) j N s ?_ ?_ ?_ ?_ ?_ ?_ t w hw
  · exact inc_injective F E K
  · exact inc_action F E K
  · exact norm_action F E K
  · exact norm_eq_one_iff F E K
  · exact orbit_lc F E K
  · exact fun x σ => Units.ext (σ.commutes (x : F))

private theorem scalar_descent [IsGalois F K] (x : Kˣ) (h : ∀ σ : Gal(K/F), σ • x = x) :
    ∃ t : Fˣ, s t = x := by
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (x : K)).mpr
    (fun σ => congrArg Units.val (h σ))
  have hne : a ≠ 0 := by
    intro he
    exact x.ne_zero (by rw [← ha, he, map_zero])
  exact ⟨Units.mk0 a hne, Units.ext ha⟩

private theorem lift [Algebra.IsSeparable F E] [IsSepClosure F K] (t : Fˣ) :
    ∃ w : (W).affinePoints R, N w = s t := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  let emb : E →ₐ[F] K := IsSepClosed.lift
  let : Algebra E K := emb.toRingHom.toAlgebra
  have : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq fun a => (emb.commutes a).symm
  obtain ⟨x, _, hx⟩ := exists_tensorNorm_torsion_lift (F := F) (B := E) 0 (s t) (pow_zero _)
  refine ⟨(U).symm x, ?_⟩
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  exact hx

private theorem norm_extend (x : rationalPoints W) :
    N (GaloisPoint.extend F K W (rationalCoeffEquiv F W x)) =
      s (Units.map (Algebra.norm F) (WeilGm.rationalUnitsEquiv F E x)) := by
  have h := WeilGm.extensionUnitsEquiv_extend F K E x
  change U (baseChangeCoeffEquiv F K W (rationalExtend F K W x)) = _ at h
  rw [baseChangeCoeffEquiv_rationalExtend] at h
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h]
  exact tensorNormUnits_left (F := F) (L := K) (WeilGm.rationalUnitsEquiv F E x)

private theorem rational_norm [IsGalois F K] (t : Fˣ) :
    t ∈ (Units.map (Algebra.norm F (S := E))).range ↔
      ∃ w : (W).affinePoints R, (∀ σ : Gal(K/F), σ • w = w) ∧ N w = s t := by
  have : IsAffine (W).X.left := by
    change IsAffine (Spec _)
    infer_instance
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨x, rfl⟩ := (WeilGm.rationalUnitsEquiv F E).surjective a
    exact ⟨_, fun σ => conjugate_extend F K W σ _, norm_extend F E K x⟩
  · rintro ⟨w, hw, ht⟩
    obtain ⟨y, rfl⟩ := (mem_range_extend_iff_algebraic F K W w).mpr hw
    obtain ⟨x, rfl⟩ := (rationalCoeffEquiv F W).surjective y
    rw [norm_extend] at ht
    exact ⟨WeilGm.rationalUnitsEquiv F E x, Units.ext
      ((algebraMap F K).injective (congrArg Units.val ht))⟩

/-- The finite-level tensor-unit form of Hilbert 90 for the Weil restriction. -/
private theorem finite_coboundary [Algebra.IsSeparable F E] [FiniteDimensional F K]
    [IsGalois F K] (emb : E →ₐ[F] K) (c : Gal(K/F) → (W).affinePoints R)
    (hc : ∀ σ τ, c (σ * τ) = c σ * σ • c τ) :
    ∃ w, ∀ σ, c σ = w⁻¹ * σ • w := by
  let : Algebra E K := emb.toRingHom.toAlgebra
  have : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq fun a => (emb.commutes a).symm
  have hd (σ τ : Gal(K/F)) : U (c (σ * τ)) = tensorAction F E K σ (U (c τ)) * U (c σ) := by
    rw [hc, map_mul, units_action, mul_comm]
  obtain ⟨b, hb⟩ := exists_tensorCoboundary (fun σ => U (c σ)) hd
  refine ⟨(U).symm b, fun σ => (U).injective ?_⟩
  rw [map_mul, map_inv, units_action, MulEquiv.apply_symm_apply, mul_comm, ← div_eq_mul_inv]
  exact (hb σ).symm

open GaloisCocycleFiniteRecovery

/-- Recover the cocycle over a finite Galois subextension that also contains a copy of E. -/
private theorem coboundary [Algebra.IsSeparable F E] [IsSepClosure F K]
    (z : TwistedConjugacy.Cocycle Gal(K/F) ((W).affinePoints R)) (hz : IsLocallyConstant z.val) :
    ∃ w, ∀ σ, z.val σ = w⁻¹ * σ • w := by
  have : IsAffine (W).X.left := by
    change IsAffine (Spec _)
    infer_instance
  have h1 : z.val 1 = 1 := by
    apply mul_left_cancel (a := z.val 1)
    simpa only [one_mul, one_smul, mul_one] using (z.property 1 1).symm
  obtain ⟨L, hL, hsub⟩ := (krullTopology_mem_nhds_one_iff F K _).mp
    ((hz.isOpen_fiber 1).mem_nhds h1)
  have : IsSepClosed K := IsSepClosure.sep_closed F
  let emb : E →ₐ[F] K := IsSepClosed.lift
  have : FiniteDimensional F emb.fieldRange := emb.equivFieldRange.toLinearEquiv.finiteDimensional
  let M := IntermediateField.normalClosure F ↥(L ⊔ emb.fieldRange) K
  have hM : L ⊔ emb.fieldRange ≤ M := IntermediateField.le_normalClosure _
  let e := (IntermediateField.inclusion (le_sup_right.trans hM)).comp emb.equivFieldRange.toAlgHom
  have htriv (σ) (hσ : σ ∈ M.fixingSubgroup) : z.val σ = 1 :=
    hsub (IntermediateField.fixingSubgroup_le (le_sup_left.trans hM) hσ)
  obtain ⟨b, hb⟩ := finite_coboundary F E M e (value W z.val z.property M htriv)
    (value_mul W z.val z.property M htriv)
  refine ⟨relativeExtend F M K W b, fun σ => ?_⟩
  rw [← extend_value W z.val z.property M htriv σ, hb, map_mul, map_inv]
  exact congrArg (_ * ·) (relativeExtend_conjugate F M K W σ b)

end Points
end NormBoundary

open NormBoundary GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

/-- The norm connecting homomorphism identifies the quotient by rational norms
with the locally constant first cohomology of the norm-one torus. -/
theorem normBoundary : NormBoundaryStatement.{u} := by
  intro F E K _ _ _ _ _ _ _ _
  let := (WeilGm.commGroupScheme (CommRingCat.of F) E).comm
  let := (WeilGm.normOneCommGroupScheme (CommRingCat.of F) E).comm
  let i := affinePointsTarget (WeilGm.normOne (CommRingCat.of F) E)
    (WeilGm.normOneι (CommRingCat.of F) E) (CommAlgCat.of F K)
  let n := (Langlands.Algebra.tensorNormUnits F E K).comp
    (WeilGm.affineUnitsEquiv (CommRingCat.of F) E (CommAlgCat.of F K)).toMonoidHom
  refine comparison (Γ := Gal(K/F)) (C := Kˣ) (D := Fˣ)
    (A := affinePoints (WeilGm.normOne (CommRingCat.of F) E) (CommAlgCat.of F K))
    (B := affinePoints (WeilGm.groupScheme (CommRingCat.of F) E) (CommAlgCat.of F K))
    i n (Units.map (algebraMap F K).toMonoidHom) ?_ ?_ ?_ ?_ ?_ ?_
    (Units.map (Algebra.norm F (S := E))).range ?_ ?_ ?_
  · exact inc_injective F E K
  · exact inc_action F E K
  · exact norm_action F E K
  · exact norm_eq_one_iff F E K
  · exact scalar_descent F K
  · exact NormBoundary.lift F E K
  · exact exists_cocycle F E K
  · exact rational_norm F E K
  · exact coboundary F E K

end Langlands.Endoscopy.LocalDuality
