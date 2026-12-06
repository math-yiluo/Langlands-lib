import Langlands.BaseChange.SemisimpleOrbitClosed
import Langlands.BaseChange.RankOneCyclicOrbitalGeometry
import Langlands.Shimura.Unitary.KottwitzMinusculeSupport
import Langlands.Shimura.Unitary.KottwitzSplitChartCoordinates

/-! Closed orbits of semisimple elements in split charts. -/

noncomputable section

open NumberField IsDedekindDomain Polynomial Topology
open scoped BigOperators TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange Langlands.Unramified

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

attribute [local instance] splitGeometricBaseAlgebra extensionAlgebraInst extensionScalarTowerInst

private local instance (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

private theorem isIntegral_geometricBase (a : PadicAlgCl p) : IsIntegral (BaseField p) a := by
  let e := (baseFieldEquiv p).symm.toRingHom
  refine ⟨(minpoly ℚ_[p] a).map e,
    (minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) a)).map e, ?_⟩
  have he : (algebraMap (BaseField p) (PadicAlgCl p)).comp e =
      algebraMap ℚ_[p] (PadicAlgCl p) := by
    ext r
    change algebraMap ℚ_[p] (PadicAlgCl p) (baseFieldEquiv p ((baseFieldEquiv p).symm r)) = _
    rw [AlgEquiv.apply_symm_apply]
  change aeval a ((minpoly ℚ_[p] a).map e) = 0
  rw [← aeval_eq_aeval_map he]
  exact minpoly.aeval _ _

private theorem exists_separable_polynomial_for_family {I : Type*} [Fintype I]
    (a : I → PadicAlgCl p) :
    ∃ P : (BaseField p)[X], P.Separable ∧ ∀ i, aeval (a i) P = 0 := by
  classical
  let : CharZero (BaseField p) := Algebra.charZero_of_charZero ℚ (BaseField p)
  let q := fun i => minpoly (BaseField p) (a i)
  let s := Finset.univ.image q
  have hq : ∀ f ∈ s, f.Monic ∧ Irreducible f := by
    intro f hf
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨minpoly.monic (isIntegral_geometricBase (a i)),
      minpoly.irreducible (isIntegral_geometricBase (a i))⟩
  refine ⟨∏ f ∈ s, f, separable_prod' (fun f hf g hg hne => ?_)
    (fun f hf => (hq f hf).2.separable), fun i => ?_⟩
  · refine ((hq f hf).2.isCoprime_or_dvd g).resolve_right fun hd => hne ?_
    exact dvd_antisymm_of_normalize_eq (hq f hf).1.normalize_eq_self
      (hq g hg).1.normalize_eq_self hd ((hq f hf).2.dvd_symm (hq g hg).2 hd)
  · have hi : q i ∈ s := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    exact aeval_eq_zero_of_dvd_aeval_eq_zero (Finset.dvd_prod_of_mem id hi) (minpoly.aeval _ _)

private theorem aeval_pointMatrices_of_conj (C : GeometricChart c θ)
    {g y : GeometricPoints σ p} {P : (BaseField p)[X]} (i : K →+* ℂ)
    (h : aeval (pointMatrices C (AlgHom.id ℚ _) (g⁻¹ * y * g) i) P = 0) :
    aeval (pointMatrices C (AlgHom.id ℚ _) y i) P = 0 := by
  let e := pointMatrixUnit C (AlgHom.id ℚ (PadicAlgCl p)) i
  change aeval (e (g⁻¹ * y * g)).val P = 0 at h
  change aeval (e y).val P = 0
  rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, aeval_unit_conj] at h
  have he := congrArg (fun M => (e g).val * M * ((e g)⁻¹).val) h
  rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc, Units.mul_inv, mul_one,
    mul_zero, zero_mul] at he
  exact he

private theorem exists_separable_polynomial_of_semisimple (C : GeometricChart c θ)
    {gamma : LocalPoints σ (rationalPrimePlace p)} (hss : IsSemisimple C gamma) :
    ∃ P : (BaseField p)[X], P.Separable ∧
      ∀ i, aeval (pointMatrices C (AlgHom.id ℚ _) (baseGeometricPoints gamma) i) P = 0 := by
  classical
  obtain ⟨g, hg⟩ := hss
  let M := pointMatrices C (AlgHom.id ℚ _) (g⁻¹ * baseGeometricPoints gamma * g)
  let a := fun ik : (K →+* ℂ) × Fin n => M ik.1 ik.2 ik.2
  let : Fintype (K →+* ℂ) := Fintype.ofFinite _
  obtain ⟨P, hP, ha⟩ := exists_separable_polynomial_for_family a
  refine ⟨P, hP, fun i => aeval_pointMatrices_of_conj C (g := g) i ?_⟩
  have hdiag : M i = Matrix.diagonal (fun k => a (i, k)) := by
    ext k l
    by_cases h : k = l
    · subst l
      simp [a, Matrix.diagonal_apply_eq]
    · exact (hg i k l h).trans (Matrix.diagonal_apply_ne _ h).symm
  change aeval (M i) P = 0
  rw [hdiag]
  change aeval (Matrix.diagonalAlgHom (BaseField p) (fun k : Fin n => a (i, k))) P = 0
  rw [aeval_algHom_apply]
  have hentries : aeval (fun k : Fin n => a (i, k)) P = 0 := by
    funext k
    exact (aeval_algHom_apply
      (Pi.evalAlgHom (BaseField p) (fun _ : Fin n => PadicAlgCl p) k) _ P).symm.trans (ha (i, k))
  rw [hentries, map_zero]

private theorem aeval_eq_zero_of_geometric
    {S : Type*} [Field S] [Algebra ℚ S] [Algebra (BaseField p) S]
    [IsScalarTower ℚ (BaseField p) S]
    (C : GeometricChart c θ) (e : S →ₐ[ℚ] PadicAlgCl p)
    (he : ∀ r : BaseField p, e (algebraMap (BaseField p) S r) =
      algebraMap (BaseField p) (PadicAlgCl p) r)
    (x : σ.rationalInvolution.Points S) {P : (BaseField p)[X]}
    (h : ∀ i, aeval (pointMatrices C (AlgHom.id ℚ _) (σ.rationalInvolution.pointsMap e x) i) P = 0) :
    aeval (x.1.1 : S ⊗[ℚ] A) P = 0 := by
  let f : S ⊗[ℚ] A →ₐ[BaseField p] ((K →+* ℂ) → Matrix (Fin n) (Fin n) (PadicAlgCl p)) :=
    { C.coordinatesOver e with
      commutes' := fun r => by
        funext i
        change C.coordinatesOver e (algebraMap (BaseField p) (S ⊗[ℚ] A) r) i =
          algebraMap (BaseField p) ((K →+* ℂ) → Matrix (Fin n) (Fin n) (PadicAlgCl p)) r i
        rw [show algebraMap (BaseField p) (S ⊗[ℚ] A) r =
              algebraMap S (S ⊗[ℚ] A) (algebraMap (BaseField p) S r) by rfl]
        rw [C.coordinatesOver_scalar, he, Pi.algebraMap_apply, Matrix.algebraMap_eq_diagonal]
        rfl }
  apply C.coordinatesOver_injective e
  change f (aeval (x.1.1 : S ⊗[ℚ] A) P) = f 0
  rw [map_zero, ← aeval_algHom_apply]
  funext i
  rw [show (aeval (f (x.1.1 : S ⊗[ℚ] A)) P) i =
      aeval (f (x.1.1 : S ⊗[ℚ] A) i) P from
    (aeval_algHom_apply (Pi.evalAlgHom (BaseField p) _ i) _ P).symm]
  change aeval (pointMatrices C e x i) P = 0
  have hi := h i
  simp only [pointMatrices, AlgebraInvolution.changeCoefficients_id, AlgHom.id_apply] at hi
  exact hi

private def extensionChartFactorAlgHom
    (D : TestDatum.{u, v, w, uU} c θ nfun j) (v : FinitePlacesAbove K (rationalPrimePlace p)) :
    D.extension.field.Carrier ⊗[ℚ] A →ₐ[BaseField p]
      Matrix (Fin n) (Fin n) (v.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier) :=
  { (Pi.evalRingHom _ v).comp (extensionChart c D.extension.field.Carrier).toRingHom with
    commutes' := fun r => by
      change extensionChart c D.extension.field.Carrier
        (algebraMap (BaseField p) (D.extension.field.Carrier ⊗[ℚ] A) r) v = _
      rw [show algebraMap (BaseField p) (D.extension.field.Carrier ⊗[ℚ] A) r =
        AlgebraInvolution.changeCoefficients (IsScalarTower.toAlgHom ℚ (BaseField p) _)
          (algebraMap (BaseField p) (BaseField p ⊗[ℚ] A) r) by
            rw [AlgebraInvolution.changeCoefficients_scalar]
            rfl]
      ext k l
      rw [extensionChart_baseChange, chartEquiv_algebraMap, Matrix.algebraMap_eq_diagonal,
        Matrix.algebraMap_eq_diagonal]
      by_cases h : k = l
      · subst l
        rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
        rfl
      · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h, TensorProduct.zero_tmul] }

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

private theorem isClosed_range_rankOneConj {F : Type*} [Field F] [TopologicalSpace F]
    [T2Space F] (a : GeneralLinear 1 F) :
    IsClosed (Set.range fun g : GeneralLinear 1 F => g⁻¹ * a * g) := by
  have : T2Space (Matrix (Fin 1) (Fin 1) F) :=
    inferInstanceAs (T2Space (Fin 1 → Fin 1 → F))
  simpa only [rankOne_inv_mul_mul_eq, Set.range_const] using
    (isClosed_singleton (X := GeneralLinear 1 F) (x := a))

section Base

attribute [local instance] heckeGeneralLinearTopology heckeGeneralLinearT2

/-- Every element of the stable class of a geometrically semisimple base point
has closed conjugacy class in the split chart group. -/
theorem isClosed_range_splitChart_conj (hsplit : IsSplitAbovePrime E K p)
    (C : GeometricChart c θ) {gamma x : LocalPoints σ (rationalPrimePlace p)}
    (hss : IsSemisimple C gamma) (hx : IsStablyConjugate gamma x) :
    IsClosed (Set.range fun g : LocalPoints σ (rationalPrimePlace p) => g⁻¹ * x * g) := by
  obtain ⟨P, hP, hgamma⟩ := exists_separable_polynomial_of_semisimple C hss
  obtain ⟨g, hg⟩ := hx
  have ht := aeval_eq_zero_of_geometric C (baseEmbedding p)
    (fun r => by rw [Algebra.algebraMap_self, RingHom.id_apply]; rfl)
    x (P := P) (fun i => aeval_pointMatrices_of_conj C (g := g) i (hg.symm ▸ hgamma i))
  let e := baseCoordinates c hsplit
  refine isClosed_range_of_pi_prod_coordinates e.toHomeomorph _
      (fun v a => a⁻¹ * (e x).1 v * a) (fun a => a⁻¹ * (e x).2 * a) ?_ ?_ ?_
  · intro a
    change e (a⁻¹ * x * a) = _
    rw [map_mul, map_mul, map_inv]
    rfl
  · intro v
    let F := (splitPlaceField v.1).Carrier
    let : Algebra (BaseField p) (splitPlaceField v.1).Carrier :=
      inferInstanceAs (Algebra (BaseField p) (v.1.1.adicCompletion K))
    have : T2Space F := (splitPlaceField v.1).canonicalTopologicalData.fieldT2
    have : T2Space (Matrix (Fin n) (Fin n) F) :=
      inferInstanceAs (T2Space (Fin n → Fin n → F))
    have ha : aeval ((e x).1 v).val P = 0 := by
      let f := (Pi.evalAlgHom (BaseField p) _ v.1).comp (chartAlgEquiv c).toAlgHom
      change aeval (f (x.1.1 : BaseField p ⊗[ℚ] A)) P = 0
      rw [aeval_algHom_apply, ht, map_zero]
    exact isClosed_range_unitConj_of_separable (isOpen_range_matrixUnits F F n)
      ((e x).1 v) P hP ha
  · have := (PadicField.rational p).canonicalTopologicalData.fieldT2
    exact isClosed_range_rankOneConj (e x).2

end Base

attribute [local instance] factorAlgebra factorTopology factor_isModuleTopology factor_isTopologicalRing

private local instance (D : TestDatum.{u, v, w, uU} c θ nfun j) :
    TopologicalSpace D.extension.field.Carrier :=
  D.extension.localData.topology

/-- A point whose ordered norm is stably conjugate to a geometrically semisimple
base point has closed twisted conjugacy class in the split extension group. -/
theorem isClosed_range_splitChart_twistedConj (hsplit : IsSplitAbovePrime E K p)
    (D : TestDatum.{u, v, w, uU} c θ nfun j)
    {gamma : LocalPoints σ (rationalPrimePlace p)} {δ : D.ExtensionPoints}
    (hss : IsSemisimple D.geometric gamma) (hδ : D.IsNormOf gamma δ) :
    IsClosed (Set.range fun g : D.ExtensionPoints => g⁻¹ * δ * D.twist g) := by
  obtain ⟨P, hP, hgamma⟩ := exists_separable_polynomial_of_semisimple D.geometric hss
  obtain ⟨g, hg⟩ := hδ
  have ht := aeval_eq_zero_of_geometric D.geometric (D.extension.embedding.restrictScalars ℚ)
    (extensionAlgHom D).commutes (D.norm δ) (P := P)
    (fun i => aeval_pointMatrices_of_conj D.geometric (g := g) i (hg.symm ▸ hgamma i))
  let e := extensionCoordinates D hsplit
  refine isClosed_range_of_pi_prod_coordinates e.toHomeomorph _
    (fun v a => a⁻¹ * (e δ).1 v * entrywiseAut (factorFrobenius D v.1) n a)
    (fun a => a⁻¹ * (e δ).2 * entrywiseAut D.extension.frobenius 1 a) ?_ ?_ ?_
  · intro a
    change e (a⁻¹ * δ * D.twist a) = _
    rw [map_mul, map_mul, map_inv]
    change e a⁻¹ * e δ * extensionCoordinates D hsplit (D.twist a) = _
    rw [extensionCoordinates_twist]
    rfl
  · intro v
    let F := (splitPlaceField v.1).Carrier
    let R := v.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier
    have : T2Space F := (splitPlaceField v.1).canonicalTopologicalData.fieldT2
    have : T2Space R := (factor_locallyCompact_t2 D v.1).2
    have : T2Space (Matrix (Fin n) (Fin n) R) :=
      inferInstanceAs (T2Space (Fin n → Fin n → R))
    have := factor_moduleFinite D v.1
    let z := (e δ).1 v
    have hn : cyclicNorm (factorFrobenius D v.1) (localDegree p θ nfun * j) z =
        (e (D.norm δ)).1 v :=
      (congrArg (fun y => y.1 v) (extensionCoordinates_norm D hsplit δ)).symm
    have ha : aeval (cyclicNorm (factorFrobenius D v.1) (localDegree p θ nfun * j) z).val
        P = 0 := by
      rw [hn]
      change aeval (extensionChartFactorAlgHom D v.1
        ((D.norm δ).1.1 : D.extension.field.Carrier ⊗[ℚ] A)) P = 0
      rw [aeval_algHom_apply, ht, map_zero]
    exact isClosed_range_cyclicTwistedConj_of_closedNorm (isCyclicAlgebra_factorFrobeniusOver D v.1) z
      (isClosed_range_unitConj_of_separable (isOpen_range_matrixUnits F R n) _ P hP ha)
  · have := D.extension.localData.moduleTopology
    have := D.extension.localData.fieldT2
    have := extension_isTopologicalRing D
    exact isClosed_range_cyclicTwistedConj_of_closedNorm D.extension.cyclic (e δ).2
      (isClosed_range_rankOneConj _)

end Langlands.Shimura.KottwitzLocal
