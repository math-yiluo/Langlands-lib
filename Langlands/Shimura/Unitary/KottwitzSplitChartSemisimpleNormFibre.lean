import Langlands.LinearAlgebra.MatrixConjugacyDescent
import Langlands.Shimura.Unitary.KottwitzSplitChartCoordinates
import Langlands.Shimura.Unitary.KottwitzSplitChartSingularParts

/-! # Uniqueness of the twisted class in a semisimple norm fibre at a split chart -/

noncomputable section

open NumberField IsDedekindDomain
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

attribute [local instance] extensionCharZero extensionAlgebraInst extensionScalarTowerInst

private theorem upperFactor_twistedConj_of_isNormOf
    (D : TestDatum.{u, v, w, uU} c θ nfun j) (hsplit : IsSplitAbovePrime E K p)
    {gamma : LocalPoints σ (rationalPrimePlace p)} {δ δ' : D.ExtensionPoints}
    (hδ : D.IsNormOf gamma δ) (hδ' : D.IsNormOf gamma δ') (s : UpperPlace E K p) :
    ∃ x : GeneralLinear n (s.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier),
      x⁻¹ * upperFactor D hsplit s δ * entrywiseAut (factorFrobenius D s.1) n x =
        upperFactor D hsplit s δ' := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have : IsEmpty (Fin n) := by
      rw [hn]
      infer_instance
    exact ⟨1, Units.ext (Matrix.ext fun k => isEmptyElim k)⟩
  obtain ⟨s₀, hs₀⟩ := s
  obtain ⟨i, rfl⟩ := KottwitzDual.harrisPlace_surjective p θ s₀
  let s : UpperPlace E K p := ⟨harrisPlace p θ i, hs₀⟩
  let F := (harrisPlace p θ i).1.adicCompletion K
  let T := F ⊗[BaseField p] D.extension.field.Carrier
  let τ := factorFrobenius D s.1
  let l := localDegree p θ nfun * j
  let β := Langlands.BaseChange.baseChange F T n
  let f := placeTensorEmbedding D.geometric D hn i
  let e := D.geometric.placeEmbedding i
  let geom : GeometricPoints σ p →* GeneralLinear n (PadicAlgCl p) :=
    (Units.map ((Pi.evalRingHom _ i).comp D.geometric.coordinates.toRingHom).toMonoidHom).comp
      ((MonoidHom.fst _ _).comp (σ.rationalInvolution.baseChange (PadicAlgCl p)).similitudes.subtype)
  have hbase (a : GeneralLinear n F) :
      Matrix.GeneralLinearGroup.map f (β a) = Matrix.GeneralLinearGroup.map e a := by
    apply Units.ext
    ext k m
    exact placeTensorEmbedding_algebraMap D.geometric D hn i (a k m)
  have hgeom (η : D.ExtensionPoints) :
      Matrix.GeneralLinearGroup.map f (upperFactor D hsplit s η) =
        geom (D.extensionGeometricPoints η) := by
    apply Units.ext
    change (upperFactor D hsplit s η).val.map f =
      D.geometric.coordinatesOver (D.extension.embedding.restrictScalars ℚ)
        (η.1.1 : D.extension.field.Carrier ⊗[ℚ] A) i
    rw [upperFactor_val]
    exact extensionChart_map_placeTensorEmbedding D.geometric D hn i _
  have hgeometricConj {η : D.ExtensionPoints} {a : GeneralLinear n F}
      (hη : D.IsNormOf gamma η)
      (ha : IsConj (cyclicNorm τ l (upperFactor D hsplit s η)) (β a)) :
      IsConj (Matrix.GeneralLinearGroup.map e a) (geom (baseGeometricPoints gamma)) := by
    obtain ⟨g, hg⟩ := hη
    have h := (Matrix.GeneralLinearGroup.map f).map_isConj ha
    rw [hbase, ← D.map_norm_of_twist τ _ (upperFactor_twist D hsplit s) η, hgeom] at h
    exact h.symm.trans (geom.map_isConj (isConj_iff.mpr ⟨g⁻¹, by simpa only [inv_inv] using hg⟩))
  obtain ⟨hexists, -, htwist⟩ :=
    cyclicNormLemma F T τ l n (isCyclicAlgebra_factorFrobenius D s.1)
  obtain ⟨a, g, hg⟩ := hexists (upperFactor D hsplit s δ)
  obtain ⟨a', g', hg'⟩ := hexists (upperFactor D hsplit s δ')
  have ha : IsConj (cyclicNorm τ l (upperFactor D hsplit s δ)) (β a) :=
    isConj_iff.mpr ⟨g⁻¹, by simpa only [inv_inv] using hg⟩
  have ha' : IsConj (cyclicNorm τ l (upperFactor D hsplit s δ')) (β a') :=
    isConj_iff.mpr ⟨g'⁻¹, by simpa only [inv_inv] using hg'⟩
  let : CharZero F := Algebra.charZero_of_charZero K F
  have hdesc : IsConj a a' := by
    obtain ⟨q, hq⟩ :=
      isConj_iff.mp ((hgeometricConj hδ' ha').trans (hgeometricConj hδ ha).symm)
    have hq' : Matrix.GeneralLinearGroup.map e a * q = q * Matrix.GeneralLinearGroup.map e a' :=
      (mul_inv_eq_iff_eq_mul.mp hq).symm
    obtain ⟨u, hu⟩ := Langlands.LinearAlgebra.exists_units_intertwiner_of_map e q
      (congrArg Units.val hq' : a.val.map e * q.val = q.val * a'.val.map e)
    have hu' : a * u = u * a' := Units.ext hu
    refine isConj_iff.mpr ⟨u⁻¹, ?_⟩
    rw [inv_inv, mul_assoc, hu', ← mul_assoc, inv_mul_cancel, one_mul]
  obtain ⟨z, hz⟩ := isConj_iff.mp (ha.trans ((β.map_isConj hdesc).trans ha'.symm))
  exact htwist _ _ ⟨z⁻¹, by simpa only [inv_inv] using hz⟩

variable [Module.Finite ℚ A]

/-- In a split chart, two extension points whose ordered norms are geometrically conjugate
to the same base point belong to the same Frobenius-twisted conjugacy class. -/
theorem normFibreIsTwistedClassAt_of_split_geometricNorms (hsplit : IsSplitAbovePrime E K p)
    (D : TestDatum.{u, v, w, uU} c θ nfun j) (gamma : LocalPoints σ (rationalPrimePlace p)) :
    NormFibreIsTwistedClassAt D gamma := by
  intro δ δ' hδ hδ'
  classical
  choose x hx using upperFactor_twistedConj_of_isNormOf D hsplit hδ hδ'
  have hnorm : D.multiplierFactor (D.norm δ) = D.multiplierFactor (D.norm δ') := by
    have hm : (D.norm δ).1.2 = (D.norm δ').1.2 :=
      Units.ext (D.extension.embedding.injective ((multiplier_norm_eq_of_isNormOf D hδ).trans
        (multiplier_norm_eq_of_isNormOf D hδ').symm))
    exact congrArg
      (Units.map (Matrix.scalar (Fin 1) :
        D.extension.field.Carrier →+* Matrix (Fin 1) (Fin 1) _).toMonoidHom) hm
  obtain ⟨-, -, htwist⟩ := cyclicNormLemma ℚ_[p] D.extension.field.Carrier D.extension.frobenius
    (localDegree p θ nfun * j) 1 D.extension.cyclic
  obtain ⟨xμ, hxμ⟩ := htwist (D.multiplierFactor δ) (D.multiplierFactor δ') ⟨1, by
    rw [inv_one, one_mul, mul_one,
      ← D.map_norm_of_twist _ _ D.multiplierFactor_twist δ,
      ← D.map_norm_of_twist _ _ D.multiplierFactor_twist δ', hnorm]⟩
  let coord := extensionCoordinatesMulEquiv D hsplit
  let y := coord.symm (x, xμ)
  have hy : coord y = (x, xμ) := coord.apply_symm_apply _
  have ht : coord (D.twist y) =
      (fun s => entrywiseAut (factorFrobenius D s.1) n (x s), entrywiseAut D.extension.frobenius 1 xμ) := by
    have h := extensionCoordinates_twist D hsplit y
    simp only [extensionCoordinates_apply, ← show coord = extensionCoordinatesMulEquiv D hsplit
      from rfl, hy] at h
    exact h
  refine ⟨y, Subgroup.mem_top _, coord.injective ?_⟩
  rw [map_mul, map_mul, map_inv, hy, ht]
  refine Prod.ext (funext fun s => ?_) ?_
  · change (x s)⁻¹ * (coord δ).1 s * entrywiseAut (factorFrobenius D s.1) n (x s) =
      (coord δ').1 s
    simpa only [coord, extensionCoordinatesMulEquiv_fst] using hx s
  · change xμ⁻¹ * (coord δ).2 * entrywiseAut D.extension.frobenius 1 xμ = (coord δ').2
    simpa only [coord, extensionCoordinatesMulEquiv_snd] using hxμ

/-- The norm-fibre assertion for semisimple elements of the split unramified charts. -/
theorem splitChartSemisimpleNormFibre : SplitChartSemisimpleNormFibreStatement.{u, v, w, uU} := by
  intro E K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ σ n p _ hsplit
    c θ Φ hΦ nfun j D B hunr hj gamma hgamma
  exact normFibreIsTwistedClassAt_of_split_geometricNorms hsplit D gamma

end Langlands.Shimura.KottwitzLocal
