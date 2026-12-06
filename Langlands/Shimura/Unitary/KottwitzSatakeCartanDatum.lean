import Langlands.Shimura.Satake.ChartCartan
import Langlands.Shimura.Unitary.KottwitzChartLevelTopologyProof
import Langlands.Shimura.Unitary.KottwitzSatakeCartanBounds
import Langlands.Shimura.Unitary.KottwitzSatakeFixedSupport
import Langlands.Shimura.Unitary.KottwitzSatakeOrbital
import Langlands.Shimura.Unitary.KottwitzSatakeUnipotent

/-! # Cartan data from diagonalization at the integral level -/

noncomputable section

open scoped Classical TensorProduct

set_option autoImplicit false

universe u v w uS

namespace Langlands.Shimura.KottwitzLocal

open NumberField KottwitzUnramified KottwitzDual SatakeAlgebra Langlands.Weil.Local

variable {E : Type u} [Field E] [NumberField E] [IsTotallyReal E]
variable {K : Type v} [Field K] [NumberField K] [IsTotallyComplex K]
variable {A : Type w} [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}
variable {S : Type uS} [Field S] [Algebra ℚ S]
variable {C : GeometricChart c θ} {e : S →ₐ[ℚ] PadicAlgCl p}

local notation "G" => σ.rationalInvolution.Points S
local notation "J" => integralLevel C e

/-- Every level double coset admits a representative diagonal at the geometric labels. -/
def HasGeometricDiagonalization (C : GeometricChart c θ) (e : S →ₐ[ℚ] PadicAlgCl p) : Prop :=
  ∀ g : G, ∃ l ∈ integralLevel C e, ∃ r ∈ integralLevel C e,
    ∀ i, (pointMatrices C e (l * g * r) i).IsDiag

private theorem pointMatrices_diagonal_inv {g : G} {i : K →+* ℂ}
    (hg : (pointMatrices C e g i).IsDiag) :
    (pointMatrices C e g⁻¹ i).IsDiag := by
  rw [← pointMatrixUnit_val, map_inv, Matrix.coe_units_inv, pointMatrixUnit_val,
    ← hg.diagonal_diag, Matrix.inv_diagonal]
  exact Matrix.isDiag_diagonal _

private theorem pointMatrices_diagonal_mul {g t : G} {i : K →+* ℂ}
    (hg : (pointMatrices C e g i).IsDiag) (ht : (pointMatrices C e t i).IsDiag) :
    (pointMatrices C e (g * t) i).IsDiag := by
  rw [pointMatrices_mul, ← hg.diagonal_diag, ← ht.diagonal_diag, Matrix.diagonal_mul_diagonal]
  exact Matrix.isDiag_diagonal _

/-- Iwasawa decomposition normalizes a diagonal point by multiplying it on
the right by a level element. -/
theorem IwasawaExponents.exists_cocharacter_rightTranslate
    {L : Subgroup (σ.rationalInvolution.Points S)}
    (I : IwasawaExponents (σ := σ) (c := c) (θ := θ) (S := S) hΦ C e L)
    (hL : L = J) {g : G} (hg : ∀ i, (pointMatrices C e g i).IsDiag) :
    ∃ d ∈ L, IsCocharacterPoint hΦ C e (I.exponent (g : G ⧸ L)) (g * d) := by
  subst L
  obtain ⟨t, u, ht, hu, he⟩ := (I.exponent_spec (g : G ⧸ J) _).mp rfl
  let k := g⁻¹ * (t * u)
  let d := g⁻¹ * t
  have hk : k ∈ J := QuotientGroup.eq.mp he
  have hku : k = d * u := (mul_assoc _ _ _).symm
  have hki : k⁻¹ = u⁻¹ * d⁻¹ := by rw [hku, mul_inv_rev]
  have huinv : IsUpperUnipotent C e u⁻¹ :=
    (mem_upperUnipotentGroup_iff C e).mp
      ((upperUnipotentGroup C e).inv_mem ((mem_upperUnipotentGroup_iff C e).mpr hu))
  have hd (i : K →+* ℂ) : (pointMatrices C e d i).IsDiag :=
    pointMatrices_diagonal_mul (pointMatrices_diagonal_inv (hg i))
      (by rw [cocharacterPoint_coordinates hΦ C e ht]; exact Matrix.isDiag_diagonal _)
  have hdi (i : K →+* ℂ) : (pointMatrices C e d⁻¹ i).IsDiag := pointMatrices_diagonal_inv (hd i)
  have hentry := (mem_integralLevel_iff C e k).mp hk
  have hdint : d ∈ J := by
    apply (mem_integralLevel_iff C e d).mpr
    constructor
    · intro i j l
      by_cases hjl : j = l
      · subst l
        have h := hentry.1 i j j
        rw [hku, pointMatrices_mul, ← (hd i).diagonal_diag, Matrix.diagonal_mul,
          hu.2.1, mul_one] at h
        exact h
      · rw [hd i hjl]
        exact zero_mem _
    · intro i j l
      by_cases hjl : j = l
      · subst l
        have h := hentry.2 i j j
        rw [hki, pointMatrices_mul, ← (hdi i).diagonal_diag, Matrix.mul_diagonal,
          huinv.2.1, one_mul] at h
        exact h
      · rw [hdi i hjl]
        exact zero_mem _
  refine ⟨d, hdint, ?_⟩
  simpa only [d, mul_inv_cancel_left] using ht

private theorem finite_doubleCosets_of_compactOpen {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] {L : Subgroup H}
    (ho : IsOpen (L : Set H)) (hc : IsCompact (L : Set H)) (t : H) :
    (doubleCosets L t).Finite := by
  let : DiscreteTopology (H ⧸ L) := QuotientGroup.discreteTopology_iff.mpr ho
  let f : H → H ⧸ L := fun k => ↑(k * t)
  have hcont : Continuous f := QuotientGroup.continuous_mk.comp (continuous_mul_const t)
  have he : doubleCosets L t = f '' (L : Set H) := by
    ext q
    exact ⟨fun ⟨⟨k, hk⟩, h⟩ => ⟨k, hk, h⟩, fun ⟨k, hk, h⟩ => ⟨⟨k, hk⟩, h⟩⟩
  rw [he]
  exact (hc.image hcont).finite_of_discrete

set_option maxHeartbeats 600000 in
/-- Diagonalization, the relative Weyl lifts, and the geometric minor bounds give
a Cartan datum on the dominant fixed cocharacters of an integral level. -/
def cartanDatumOfGeometricDiagonalization
    {L : Subgroup (σ.rationalInvolution.Points S)}
    (I : IwasawaExponents (σ := σ) (c := c) (θ := θ) (S := S) hΦ C e L)
    (hL : L = J)
    (hn : 0 < n) (r : ℕ) (he : ∀ s, (geometricFrobenius p ^ r) (e s) = e s)
    (hc : ∀ a : Cocharacter E n, cocharPullback n (frobeniusCMPerm hΦ θ ^ r) a = a →
      ∃ t : G, IsCocharacterPoint hΦ C e a t)
    (hw : ∀ s : (E →+* ℝ) → Equiv.Perm (Fin n),
      IsGaloisFixedWeylElement (frobeniusCMPerm hΦ θ ^ r) s →
        ∃ g ∈ L, IsWeylPoint hΦ C e s g)
    (hd : HasGeometricDiagonalization C e) (hf : ∀ t : G, (doubleCosets L t).Finite) :
    CartanDatum I.iwasawaValuation := by
  let D := dominantFixedCocharacters (n := n) (frobeniusCMPerm hΦ θ ^ r)
  let t (a : Cocharacter E n) : G := if ha : a ∈ D then (hc a ha.2).choose else 1
  have ht (a : Cocharacter E n) (ha : a ∈ D) : IsCocharacterPoint hΦ C e a (t a) := by
    simpa only [t, dite_eq_left ha] using (hc a ha.2).choose_spec
  refine
    { D := D
      le := cocharacterDominanceLE
      le_refl := cocharacterDominanceLE_refl
      le_trans := cocharacterDominanceLE_trans
      le_antisymm := cocharacterDominanceLE_antisymm
      finite_le := finite_dominantFixed_le _
      t := t
      val_t := fun a ha => ?_
      cover := fun q => ?_
      le_of_mem := fun a ha q hq => ?_
      finite_cosets := fun a _ => hf (t a) }
  · apply (I.exponent_spec _ _).mpr
    exact ⟨t a, 1, ht a ha, (mem_upperUnipotentGroup_iff C e).mp (one_mem _),
      by rw [mul_one]⟩
  · let g := Quotient.out q
    obtain ⟨l, hl, k, hk, hg⟩ := hd g
    let b := I.exponent ((l * g * k : G) : G ⧸ L)
    have hb : cocharPullback n (frobeniusCMPerm hΦ θ ^ r) b = b :=
      I.exponent_frobenius_fixed hn he _
    obtain ⟨d, hd, htd⟩ := I.exists_cocharacter_rightTranslate hL hg
    obtain ⟨s, hs, hdom, hfix⟩ := exists_weylAct_dominant hb
    obtain ⟨z, hz, hW⟩ := hw s hs
    let a := weylAct s b
    have ha : a ∈ D := ⟨hdom, hfix⟩
    have heq : z * (l * g * k * d) * z⁻¹ = t a :=
      (IsWeylPoint.conj_cocharacterPoint hΦ C e hW htd).unique hn (ht a ha)
    have hl' : l ∈ L := hL.symm ▸ hl
    have hk' : k ∈ L := hL.symm ▸ hk
    refine ⟨a, ha, ⟨⟨(z * l)⁻¹, L.inv_mem (L.mul_mem hz hl')⟩, ?_⟩⟩
    change (↑((z * l)⁻¹ * t a) : G ⧸ L) = q
    rw [← QuotientGroup.out_eq' q, ← heq, QuotientGroup.eq]
    have hgroup : ((z * l)⁻¹ * (z * (l * g * k * d) * z⁻¹))⁻¹ * g =
        z * d⁻¹ * k⁻¹ := by group
    rw [hgroup]
    exact L.mul_mem (L.mul_mem hz (L.inv_mem hd)) (L.inv_mem hk')
  · subst L
    obtain ⟨k, rfl⟩ := hq
    rw [IwasawaExponents.iwasawaValuation_coset]
    exact I.cocharacterDominanceLE_of_level_mul ha.1 (ht a ha) k.2 hn

/-- The chart's base-field Cartan diagonalization is diagonal at every geometric label. -/
theorem base_hasGeometricDiagonalization
    (hunr : IsUnramifiedAt (rationalPrimePlace p) K) :
    HasGeometricDiagonalization C (baseEmbedding p) := by
  intro g
  obtain ⟨l, hl, k, hk, hd⟩ :=
    KottwitzUnramified.Satake.exists_diagonal_in_double_coset c hunr g
  refine ⟨l, (integralLevel_base C).symm ▸ hl, k, (integralLevel_base C).symm ▸ hk, ?_⟩
  intro i x y hxy
  rw [pointMatrices, C.extendsChart, Matrix.map_apply]
  have h := hd (harrisPlace p θ i) hxy
  change chartEquiv c.charts ((l * g * k).1.1 : BaseField p ⊗[ℚ] A)
    (harrisPlace p θ i) x y = 0 at h
  rw [h, map_zero]

variable [Module.Finite ℚ A]

/-- Cartan data for the base chart with its geometric Iwasawa exponent. -/
def baseGeometricCartanDatum (hn : 0 < n) (hunr : IsUnramifiedAt (rationalPrimePlace p) K)
    (I : IwasawaExponents (σ := σ) (c := c) (θ := θ) (S := BaseField p)
      hΦ C (baseEmbedding p) c.level) :
    CartanDatum I.iwasawaValuation := by
  obtain ⟨ho, hc⟩ := (chartLevelTopology.{u, v, w, 0} σ n hn p hunr c θ C).1
  exact cartanDatumOfGeometricDiagonalization I (integralLevel_base C).symm hn 1
    (geometricFrobenius_pow_baseEmbedding 1)
    (fun _ ha => exists_baseCocharacterPoint hn hunr (by simpa only [pow_one] using ha))
    (fun _ hs => exists_baseWeylPoint hΦ C hn hunr (by simpa only [pow_one] using hs))
    (base_hasGeometricDiagonalization hunr) (finite_doubleCosets_of_compactOpen ho hc)

private local instance (F : PadicField.{uS} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero ℚ_[p] F.Carrier

attribute [local instance] extensionAlgebraInst extensionScalarTowerInst

/-- Cartan data for a Frobenius extension in which the integral level
diagonalizes the double cosets. -/
def extensionGeometricCartanDatum (hn : 0 < n) (hunr : IsUnramifiedAt (rationalPrimePlace p) K)
    {r : ℕ} (X : FrobeniusExtension.{uS} p r)
    (I : IwasawaExponents (σ := σ) (c := c) (θ := θ) (S := X.field.Carrier)
      hΦ C (X.embedding.restrictScalars ℚ) (integralLevel C (X.embedding.restrictScalars ℚ)))
    (hd : HasGeometricDiagonalization C (X.embedding.restrictScalars ℚ)) :
    CartanDatum I.iwasawaValuation := by
  letI := X.localData.topology
  letI := X.localData.valuativeRel
  letI := X.localData.localField
  obtain ⟨ho, hc⟩ := (chartLevelTopology.{u, v, w, uS} σ n hn p hunr c θ C).2 r X
  exact cartanDatumOfGeometricDiagonalization I rfl hn r X.geometricFrobenius_pow_fixes
    (fun a ha => exists_extensionCocharacterPoint hn hunr X (a := a) ha)
    (fun s hs => exists_extensionWeylPoint hΦ C hn hunr X (s := s) hs)
    hd (finite_doubleCosets_of_compactOpen ho hc)

end Langlands.Shimura.KottwitzLocal
