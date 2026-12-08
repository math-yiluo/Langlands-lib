import Langlands.BaseChange.DeterminantSliceEllipticNonvanishing
import Langlands.BaseChange.DeterminantSlicePseudoCoefficientStatement
import Langlands.BaseChange.CentralQuotientWindowMeasure
import Langlands.BaseChange.TwistedCharacter.InductionTwist
import Langlands.Representation.Parabolic.NormalizedInductionCentralProof
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Group.GL.BlockDeterminant
import Langlands.Representation.Hecke.CommonInvarianceProof
import Langlands.Representation.Hecke.IntegratedConvolution
import Langlands.Representation.Parabolic.LeviCenterRestriction
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Pseudo-coefficients normalized on determinant slices: a reduction

For a nonarchimedean local field `F` of characteristic zero, the module proves that
`DeterminantSlicePseudoCoefficientExistenceStatement` follows from
`CuspidalPseudoCoefficientExistenceStatement` and `DeterminantSliceEllipticNonvanishingStatement`
(`determinantSlicePseudoCoefficientReduction`).

A pseudo-coefficient `f₀` with clauses (a) and (b) of the cuspidal statement is replaced by a
finite combination `f` of central left translates of the cut-offs of `f₀` to the determinant
slices `j n ≤ v(det g) < (j + 1) n`, weighted by the central character `χ` and restricted to the
slice `0 ≤ v(det g) < n` (`exists_sliceNormalized_average`). The function `f` is normalized on
determinant slices; every distribution on which the centre acts through `χ` takes the same value
at `f` and `f₀`, which gives (a); and the characters of the proper inductions vanish at `f`,
because a cut-off of `f₀` by a function of `v(det g)` is a combination of unramified twists of
`f₀` and twisting `f₀` twists the inducing representation, which gives (b). Clause (d) is
`DeterminantSliceEllipticNonvanishingStatement`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory MeasureTheory.Measure HarmonicAnalysis GeneralLinear
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.JacquetLanglands

universe u uV uG uW

section Translate

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [MeasurableSpace G] [BorelSpace G]
variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
variable {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- If `a` acts on `ρ` by the scalar `c`, the character of `ρ` at the left translate
`L_a h` is `c` times its value at `h`. -/
theorem distribution_leftTranslate_of_smul (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [IsMulLeftInvariant μ] (ρ : Representation ℂ G W) (hρ : IsAdmissible ρ) (a : G) (c : ℂ)
    (hc : ∀ v, ρ a v = c • v) (h : SchwartzBruhat G) :
    Character.distribution μ ρ hρ (Hecke.TestFunction.leftTranslate a h) =
      c * Character.distribution μ ρ hρ h := by
  have hT : Character.finiteRankIntegratedAction μ ρ hρ (Hecke.TestFunction.leftTranslate a h) =
      c • Character.finiteRankIntegratedAction μ ρ hρ h := by
    apply Subtype.ext
    ext v
    change Hecke.integratedAction μ ρ hρ.1 (Hecke.TestFunction.leftTranslate a h) v =
      c • Hecke.integratedAction μ ρ hρ.1 h v
    rw [Hecke.integratedAction_leftTranslate μ ρ hρ.1 a h v, hc]
  rw [Character.distribution_apply, Character.distribution_apply, hT, map_smul, smul_eq_mul]

end Translate

section Degree

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Evaluation of test functions at a point, as a linear functional. -/
def testEval (g : G) : Module.Dual ℂ (SchwartzBruhat G) :=
  (LinearMap.proj g).comp (schwartzBruhatSubmodule G).subtype

omit [Group G] [IsTopologicalGroup G] in
theorem testEval_apply (g : G) (f : SchwartzBruhat G) : testEval g f = f g := rfl

/-- The character `m ↦ η(m mod N)` of `ℤ` defined by an additive character `η` of
`ZMod N`. -/
def zmodCharacter (N : ℕ) (η : AddChar (ZMod N) ℂ) : Multiplicative ℤ →* ℂˣ :=
  MonoidHom.toHomUnits
    { toFun := fun x => η ((Multiplicative.toAdd x : ℤ) : ZMod N)
      map_one' := by simp
      map_mul' := fun x y => by
        rw [toAdd_mul, Int.cast_add, AddChar.map_add_eq_mul] }

theorem zmodCharacter_apply (N : ℕ) (η : AddChar (ZMod N) ℂ) (x : Multiplicative ℤ) :
    (zmodCharacter N η x : ℂ) = η ((Multiplicative.toAdd x : ℤ) : ZMod N) := rfl

variable (p : G →* Multiplicative ℤ) (hp : IsLocallyConstant p)

include hp in
omit [IsTopologicalGroup G] in
theorem isOpen_ker_comp_degree (ψ : Multiplicative ℤ →* ℂˣ) :
    IsOpen ((ψ.comp p).ker : Set G) :=
  (hp.comp ψ).isOpen_fiber 1

/-- The locally constant function `g ↦ w(p g)` for a weight `w : ℤ → ℂ`. -/
def degreeWeight (w : ℤ → ℂ) : LocallyConstant G ℂ :=
  ⟨fun g => w (Multiplicative.toAdd (p g)), hp.comp _⟩

omit [IsTopologicalGroup G] in
theorem degreeWeight_apply (w : ℤ → ℂ) (g : G) :
    degreeWeight p hp w g = w (Multiplicative.toAdd (p g)) := rfl

/-- A distribution that vanishes on all twists of `f` by characters of the degree `p`
vanishes on every degree-weighted cut-off `w(p) · f`. -/
theorem distribution_degreeWeight_eq_zero (D : Distribution G) (f : SchwartzBruhat G)
    (hD : ∀ ψ : Multiplicative ℤ →* ℂˣ,
      D (characterMultiplyTest (ψ.comp p) (isOpen_ker_comp_degree p hp ψ) f) = 0)
    (w : ℤ → ℂ) : D (Distribution.multiplyTest (degreeWeight p hp w) f) = 0 := by
  classical
  let : CompactSpace (tsupport (f : G → ℂ)) :=
    isCompact_iff_compactSpace.mp f.hasCompactSupport
  have ht := (hp.comp_continuous
    (continuous_subtype_val : Continuous (Subtype.val : tsupport (f : G → ℂ) → G))).range_finite
  let S : Finset (Multiplicative ℤ) := ht.toFinset
  have hmemS : ∀ g, f g ≠ 0 → p g ∈ S := fun g hg =>
    ht.mem_toFinset.mpr ⟨⟨g, subset_tsupport _ hg⟩, rfl⟩
  have hpt : ∀ m : ℤ, D (Distribution.multiplyTest
      (degreeWeight p hp (fun k => if k = m then 1 else 0)) f) = 0 := by
    intro m
    let N : ℕ := (∑ s ∈ S, (Multiplicative.toAdd s - m).natAbs) + 1
    have hN : ∀ s ∈ S, |Multiplicative.toAdd s - m| < (N : ℤ) := by
      intro s hs
      have h1 : (Multiplicative.toAdd s - m).natAbs ≤
          ∑ s ∈ S, (Multiplicative.toAdd s - m).natAbs :=
        Finset.single_le_sum (f := fun s => (Multiplicative.toAdd s - m).natAbs)
          (fun _ _ => Nat.zero_le _) hs
      rw [Int.abs_eq_natAbs]
      change ((Multiplicative.toAdd s - m).natAbs : ℤ) <
        (((∑ s ∈ S, (Multiplicative.toAdd s - m).natAbs) + 1 : ℕ) : ℤ)
      omega
    have : NeZero N := ⟨Nat.succ_ne_zero _⟩
    have key : (N : ℂ) • Distribution.multiplyTest
        (degreeWeight p hp (fun k => if k = m then 1 else 0)) f =
        ∑ η : AddChar (ZMod N) ℂ, η (-(m : ZMod N)) •
          characterMultiplyTest ((zmodCharacter N η).comp p)
            (isOpen_ker_comp_degree p hp _) f := by
      apply Subtype.ext
      funext g
      rw [← testEval_apply, ← testEval_apply, _root_.map_sum, map_smul]
      simp only [map_smul, testEval_apply, characterMultiplyTest_apply,
        Distribution.multiplyTest_apply, degreeWeight_apply, MonoidHom.comp_apply,
        zmodCharacter_apply, smul_eq_mul]
      have he : ∀ η : AddChar (ZMod N) ℂ, η (-(m : ZMod N)) *
          (η ((Multiplicative.toAdd (p g) : ℤ) : ZMod N) * f g) =
          η (((Multiplicative.toAdd (p g) - m : ℤ) : ZMod N)) * f g := by
        intro η
        rw [← mul_assoc, ← AddChar.map_add_eq_mul, Int.cast_sub, neg_add_eq_sub]
      simp_rw [he, ← Finset.sum_mul, AddChar.sum_apply_eq_ite, ZMod.card]
      by_cases hg : f g = 0
      · simp [hg]
      · have hS := hN _ (hmemS g hg)
        by_cases hm : Multiplicative.toAdd (p g) = m
        · simp [hm]
        · have hne : ((Multiplicative.toAdd (p g) - m : ℤ) : ZMod N) ≠ 0 := by
            rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
            intro hd
            exact hm (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd hS))
          have hne' : ((Multiplicative.toAdd (p g) : ℤ) : ZMod N) - (m : ZMod N) ≠ 0 := by
            rwa [← Int.cast_sub]
          simp [hm, hne']
    have h2 := congrArg D key
    rw [map_smul, _root_.map_sum] at h2
    simp only [map_smul, hD, smul_zero, Finset.sum_const_zero] at h2
    exact (smul_eq_zero.mp h2).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hsplit : Distribution.multiplyTest (degreeWeight p hp w) f =
      ∑ s ∈ S, w (Multiplicative.toAdd s) • Distribution.multiplyTest
        (degreeWeight p hp (fun k => if k = Multiplicative.toAdd s then 1 else 0)) f := by
    apply Subtype.ext
    funext g
    rw [← testEval_apply, ← testEval_apply, _root_.map_sum]
    simp only [map_smul, testEval_apply, Distribution.multiplyTest_apply, degreeWeight_apply,
      smul_eq_mul]
    by_cases hg : f g = 0
    · simp [hg]
    · rw [Finset.sum_eq_single (p g)]
      · simp
      · intro s _ hs
        have : Multiplicative.toAdd (p g) ≠ Multiplicative.toAdd s := fun h => hs (by
          rw [← ofAdd_toAdd s, ← h, ofAdd_toAdd])
        simp [this]
      · intro h
        exact absurd (hmemS g hg) h
  rw [hsplit, _root_.map_sum]
  exact Finset.sum_eq_zero fun s _ => by rw [map_smul, hpt, smul_zero]

end Degree

section InducedTwist

variable {G M X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] [Group M] [AddCommGroup X] [Module ℂ X]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
  (P : Subgroup G) (p : P →* M) (Ξ : Representation ℂ M X)

/-- Multiplying tests by a smooth character `ψ` of `G` that restricts on `P` to `η ∘ p`
turns the character of `Ind_P^G (Ξ ∘ p)` into the character of `Ind_P^G ((Ξ ⊗ η) ∘ p)`. -/
theorem distribution_induced_characterMultiplyTest (ψ : G →* ℂˣ)
    (hψ : IsOpen (ψ.ker : Set G)) (η : M →* ℂˣ) (hη : ∀ x : P, ψ x = η (p x))
    (h : IsAdmissible (Induction.smoothInduced P (Ξ.comp p))) :
    ∃ h' : IsAdmissible (Induction.smoothInduced P ((twist η Ξ).comp p)),
      ∀ f, Character.distribution μ (Induction.smoothInduced P (Ξ.comp p)) h
          (characterMultiplyTest ψ hψ f) =
        Character.distribution μ (Induction.smoothInduced P ((twist η Ξ).comp p)) h' f := by
  let τ := Induction.smoothInduced P (Ξ.comp p)
  let σ := (twist η Ξ).comp p
  let χ : Induction.SmoothCharacter ℂ G := ⟨ψ, hψ⟩
  let e₀ : (twist (ψ.comp P.subtype) (Ξ.comp p)).Equiv σ :=
    Representation.Equiv.mk (LinearEquiv.refl ℂ X) (fun q => by
      ext x
      change (ψ (q : G) : ℂ) • Ξ (p q) x = (η (p q) : ℂ) • Ξ (p q) x
      rw [hη q])
  let e : (twist ψ τ).Equiv (Induction.smoothInduced P σ) :=
    (Induction.smoothInductionTwistEquiv P χ (Ξ.comp p)).trans
      (Induction.smoothInducedEquiv P e₀)
  have htw : IsAdmissible (twist ψ τ) := (isAdmissible_twist_iff ψ τ hψ).mpr h
  have h' := isAdmissible_of_equiv e htw
  refine ⟨h', fun f => ?_⟩
  have h1 := twistedDistribution_twist_eq_comp μ τ h 1 ψ hψ htw
  rw [twistedDistribution_one, twistedDistribution_one] at h1
  rw [← Character.distribution_eq_of_equivariant μ _ htw _ h' e.toLinearEquiv
    (fun g f => e.toIntertwiningMap.isIntertwining _ _ g f), h1]
  rfl

end InducedTwist

section GLDegree

open Plancherel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

theorem isLocallyConstant_determinantOrder : IsLocallyConstant (determinantOrder F n) :=
  ((IsLocallyConstant.iff_continuous _).mpr (continuous_determinantOrder_toAdd F n)).comp
    Multiplicative.ofAdd

variable [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
  [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
  [TotallyDisconnectedSpace (GeneralLinear n F)]

/-- If the characters of all proper inductions from irreducible admissible representations
of the Levi subgroup of `B` (on a fixed carrier) vanish at `f₀`, they also vanish at every
cut-off `w(v(det g)) · f₀`: such a cut-off is a combination of unramified twists of `f₀`,
and twisting `f₀` amounts to twisting the inducing representation. -/
theorem distribution_smoothInduced_degreeWeight_eq_zero (μ : Measure (GeneralLinear n F))
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (B : BlockShape n) {X : Type uV} [AddCommGroup X] [Module ℂ X]
    (Ξ : Representation ℂ (B.Levi F) X) (hΞ : IsAdmissible Ξ) (hirr : Ξ.IsIrreducible)
    (h : IsAdmissible (Induction.smoothInduced (B.parabolic F) (Ξ.comp (B.leviProjection F))))
    (f₀ : SchwartzBruhat (GeneralLinear n F))
    (hb : ∀ Ξ' : Representation ℂ (B.Levi F) X, IsAdmissible Ξ' → Ξ'.IsIrreducible →
      ∀ h' : IsAdmissible
          (Induction.smoothInduced (B.parabolic F) (Ξ'.comp (B.leviProjection F))),
        Character.distribution μ _ h' f₀ = 0)
    (w : ℤ → ℂ) :
    Character.distribution μ _ h (Distribution.multiplyTest
      (degreeWeight (determinantOrder F n) isLocallyConstant_determinantOrder w) f₀) = 0 := by
  apply distribution_degreeWeight_eq_zero _ _ _ f₀ _ w
  intro ψ
  let ψ' := ψ.comp (determinantOrder F n)
  let η := ψ'.comp (B.leviEmbedding F)
  have hηopen : IsOpen (η.ker : Set (B.Levi F)) :=
    ((isLocallyConstant_determinantOrder.comp_continuous
      (B.leviEmbeddingContinuous F).continuous).comp ψ).isOpen_fiber 1
  have hη : ∀ x : B.parabolic F, ψ' x = η (B.leviProjection F x) := by
    intro x
    change ψ (determinantOrder F n x) =
      ψ (determinantOrder F n (B.leviEmbedding F (B.leviProjection F x)))
    have hdet : determinant (x : GeneralLinear n F) =
        determinant (B.leviEmbedding F (B.leviProjection F x)) := by
      let y : B.parabolic F := B.leviInParabolic F (B.leviProjection F x)
      change determinant x.val = determinant y.val
      rw [determinant_blockParabolic B x, determinant_blockParabolic B y]
      simp only [y, B.leviProjection_section]
    simp only [determinantOrder, MonoidHom.comp_apply, hdet]
  obtain ⟨h', hh'⟩ := distribution_induced_characterMultiplyTest μ (B.parabolic F)
    (B.leviProjection F) Ξ ψ' (isOpen_ker_comp_degree _ isLocallyConstant_determinantOrder ψ)
    η hη h
  rw [hh']
  exact hb _ ((isAdmissible_twist_iff η Ξ hηopen).mpr hΞ) ((isIrreducible_twist_iff η Ξ).mpr hirr)
    h'

end GLDegree

section Lift

open Plancherel

/-- Right multiplication by a fixed element permutes the cosets of a finite quotient, so a
function constant on cosets has the same sum over the chosen representatives and over their
translates. -/
theorem sum_quotient_out_mul {O : Type*} [CommGroup O] (H : Subgroup O) [Fintype (O ⧸ H)]
    (Φ : O → ℂ) (hΦ : ∀ c, ∀ h ∈ H, Φ (c * h) = Φ c) (b : O) :
    ∑ q : O ⧸ H, Φ (q.out * b) = ∑ q : O ⧸ H, Φ q.out := by
  have h1 : ∀ q : O ⧸ H, Φ (q.out * b) = Φ ((q * (b : O ⧸ H)).out) := by
    intro q
    have hq : q * (b : O ⧸ H) = ((q.out * b : O) : O ⧸ H) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']
    rw [hq]
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H (q.out * b)
    rw [hh, hΦ _ _ h.2]
  simp_rw [h1]
  exact Fintype.sum_equiv (Equiv.mulRight (b : O ⧸ H)) _ _ (fun q => rfl)

/-- The indicator, on degrees `k`, of the slice `j n ≤ k < (j + 1) n`. -/
def sliceWeight (n : ℕ) (j : ℤ) : ℤ → ℂ := fun k => if k / (n : ℤ) = j then 1 else 0

theorem sliceWeight_add_mul {n : ℕ} (hn : 0 < n) (j k : ℤ) :
    sliceWeight n j ((n : ℤ) * j + k) = sliceWeight n 0 k := by
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [sliceWeight]
  rw [show (n : ℤ) * j + k = k + j * n by ring, Int.add_mul_ediv_right _ _ hn']
  by_cases h : k / (n : ℤ) = 0
  · simp [h]
  · simp [h]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

/-- The cut-off of `f` to the determinant slice `j n ≤ v(det g) < (j + 1) n`. -/
def sliceCut (j : ℤ) (f : SchwartzBruhat (GeneralLinear n F)) :
    SchwartzBruhat (GeneralLinear n F) :=
  Distribution.multiplyTest
    (degreeWeight (determinantOrder F n) isLocallyConstant_determinantOrder (sliceWeight n j)) f

theorem sliceCut_apply (j : ℤ) (f : SchwartzBruhat (GeneralLinear n F))
    (x : GeneralLinear n F) :
    sliceCut j f x = sliceWeight n j (determinantOrder F n x).toAdd * f x := rfl

/-- The slices cover the support. -/
theorem sum_sliceCut (f : SchwartzBruhat (GeneralLinear n F)) (J : Finset ℤ)
    (hJ : ∀ x, f x ≠ 0 → (determinantOrder F n x).toAdd / (n : ℤ) ∈ J) :
    ∑ j ∈ J, sliceCut j f = f := by
  apply Subtype.ext
  funext x
  rw [← testEval_apply, ← testEval_apply, _root_.map_sum]
  simp only [testEval_apply, sliceCut_apply, sliceWeight]
  by_cases hx : f x = 0
  · simp [hx]
  · rw [Finset.sum_eq_single ((determinantOrder F n x).toAdd / (n : ℤ))]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · intro h
      exact absurd (hJ x hx) h

theorem determinantNorm_eq_one_iff (g : GeneralLinear n F) :
    determinantNorm F n g = 1 ↔ (determinantOrder F n g).toAdd = 0 := by
  change fieldNormUnits F (GeneralLinear.determinant g) = 1 ↔ _
  rw [fieldNormUnits_eq_one_iff, ← toAdd_eq_zero]
  rfl

theorem fieldOrderUnits_unitGroup (c : FML.unitGroup F) :
    (fieldOrderUnits F (c : Fˣ)).toAdd = 0 := by
  have hc : (c : Fˣ) ∈ (fieldOrderUnits F).ker := by
    rw [fieldOrderUnits_ker]
    exact c.2
  rw [MonoidHom.mem_ker] at hc
  rw [hc, toAdd_one]

/-- The central element `c ϖ^j`. -/
def centralUnitShift (ϖ : Fˣ) (j : ℤ) (c : FML.unitGroup F) :
    Subgroup.center (GeneralLinear n F) :=
  GeneralLinear.scalarToCenter ((c : Fˣ) * ϖ ^ j)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem centralUnitShift_mul (ϖ : Fˣ) (j : ℤ) (c h : FML.unitGroup F) :
    centralUnitShift (n := n) ϖ j (c * h) =
      centralUnitShift ϖ j c * GeneralLinear.scalarToCenter (h : Fˣ) := by
  simp only [centralUnitShift, ← map_mul, Subgroup.coe_mul]
  rw [mul_right_comm]

/-- Multiplying by `c ϖ^j`, with `c` a unit and `ϖ` a uniformizer, shifts the order of the
determinant by `n j`. -/
theorem determinantOrder_centralUnitShift_mul (ϖ : Fˣ)
    (hϖ : fieldOrderUnits F ϖ = Multiplicative.ofAdd 1) (j : ℤ) (c : FML.unitGroup F)
    (x : GeneralLinear n F) :
    (determinantOrder F n ((centralUnitShift (n := n) ϖ j c : GeneralLinear n F) * x)).toAdd =
      n * j + (determinantOrder F n x).toAdd := by
  change (determinantOrder F n (GeneralLinear.scalar ((c : Fˣ) * ϖ ^ j) * x)).toAdd = _
  rw [determinantOrder_scalar_mul, map_mul, map_zpow, hϖ, toAdd_mul,
    fieldOrderUnits_unitGroup, toAdd_zpow, toAdd_ofAdd]
  simp

/-- **The compact lift.** Let `f₀` be a test function that is left invariant under an open
subgroup `K`, and let `χ` be a character of the centre that is trivial on the central
elements of `K`. Then there is a test function `f`, normalized on determinant slices for `χ`,
such that

* every distribution `D` with `D (L_z h) = χ(z) D(h)` for central `z` takes the same value at
  `f` and `f₀`;
* every distribution that vanishes at all central left translates of the slice cut-offs of
  `f₀` vanishes at `f`.

Explicitly, with `O` the units of the valuation ring, `H ⊆ O` the open subgroup of units
whose scalar matrix lies in `K`, `ϖ` a uniformizer and `J` the finite set of slices met by
the support of `f₀`,
`f(x) = 1_{0 ≤ v(det x) < n} · [O : H]⁻¹ ∑_{j ∈ J} ∑_{c ∈ O/H} χ(c ϖ^j) f₀(c ϖ^j x)`,
written as a finite combination of central left translates of slice cut-offs of `f₀`. -/
theorem exists_sliceNormalized_average (hn : 0 < n)
    (χ : Subgroup.center (GeneralLinear n F) →* ℂˣ) (f₀ : SchwartzBruhat (GeneralLinear n F))
    (K : OpenSubgroup (GeneralLinear n F)) (hK : ∀ k ∈ K, ∀ x, f₀ (k * x) = f₀ x)
    (hχK : ∀ z : Subgroup.center (GeneralLinear n F), (z : GeneralLinear n F) ∈ K → χ z = 1) :
    ∃ f : SchwartzBruhat (GeneralLinear n F), IsDeterminantSliceNormalized χ ⇑f ∧
      (∀ D : Distribution (GeneralLinear n F),
        (∀ (z : Subgroup.center (GeneralLinear n F)) (h : SchwartzBruhat (GeneralLinear n F)),
          D (Hecke.TestFunction.leftTranslate (z : GeneralLinear n F) h) = χ z * D h) →
        D f = D f₀) ∧
      (∀ D : Distribution (GeneralLinear n F),
        (∀ (z : Subgroup.center (GeneralLinear n F)) (j : ℤ),
          D (Hecke.TestFunction.leftTranslate (z : GeneralLinear n F) (sliceCut j f₀)) = 0) →
        D f = 0) := by
  classical
  -- the central units and a finite quotient of them
  have : CompactSpace (FML.unitGroup F) :=
    isCompact_iff_compactSpace.mp (isCompact_unitGroup F)
  let H : Subgroup (FML.unitGroup F) :=
    K.toSubgroup.comap ((GeneralLinear.scalar (n := n) (R := F)).comp (FML.unitGroup F).subtype)
  have hHopen : IsOpen (H : Set (FML.unitGroup F)) :=
    K.isOpen.preimage ((GeneralLinear.scalarContinuous (n := n) (R := F)).continuous.comp
      continuous_subtype_val)
  have : Finite (FML.unitGroup F ⧸ H) := Subgroup.quotient_finite_of_isOpen H hHopen
  let : Fintype (FML.unitGroup F ⧸ H) := Fintype.ofFinite _
  obtain ⟨ϖ, hϖ⟩ := fieldOrderUnits_surjective F (Multiplicative.ofAdd 1)
  -- the finitely many slices met by the support of `f₀`
  let : CompactSpace (tsupport (f₀ : GeneralLinear n F → ℂ)) :=
    isCompact_iff_compactSpace.mp f₀.hasCompactSupport
  have ht := (isLocallyConstant_determinantOrder.comp_continuous
    (continuous_subtype_val : Continuous
      (Subtype.val : tsupport (f₀ : GeneralLinear n F → ℂ) → GeneralLinear n F))).range_finite
  let J : Finset ℤ := ht.toFinset.image (fun s => s.toAdd / (n : ℤ))
  have hJ : ∀ x, f₀ x ≠ 0 → (determinantOrder F n x).toAdd / (n : ℤ) ∈ J := fun x hx =>
    Finset.mem_image.mpr
      ⟨determinantOrder F n x, ht.mem_toFinset.mpr ⟨⟨x, subset_tsupport _ hx⟩, rfl⟩, rfl⟩
  let N : ℂ := (Fintype.card (FML.unitGroup F ⧸ H) : ℂ)
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨f, hfdef⟩ : ∃ f : SchwartzBruhat (GeneralLinear n F), f = N⁻¹ • ∑ j ∈ J,
      ∑ q : FML.unitGroup F ⧸ H, (χ (centralUnitShift ϖ j q.out) : ℂ) •
        Hecke.TestFunction.leftTranslate
          (((centralUnitShift (n := n) ϖ j q.out)⁻¹ : Subgroup.center (GeneralLinear n F)) :
            GeneralLinear n F) (sliceCut j f₀) := ⟨_, rfl⟩
  -- the pointwise formula
  have hf : ∀ x, f x = sliceWeight n 0 (determinantOrder F n x).toAdd *
      (N⁻¹ * ∑ j ∈ J, ∑ q : FML.unitGroup F ⧸ H, (χ (centralUnitShift ϖ j q.out) : ℂ) *
        f₀ ((centralUnitShift (n := n) ϖ j q.out : GeneralLinear n F) * x)) := by
    intro x
    have hterm : ∀ j : ℤ, ∀ q : FML.unitGroup F ⧸ H,
        testEval x ((χ (centralUnitShift ϖ j q.out) : ℂ) • Hecke.TestFunction.leftTranslate
          (((centralUnitShift (n := n) ϖ j q.out)⁻¹ : Subgroup.center (GeneralLinear n F)) :
            GeneralLinear n F) (sliceCut j f₀)) =
        sliceWeight n 0 (determinantOrder F n x).toAdd *
          ((χ (centralUnitShift ϖ j q.out) : ℂ) *
            f₀ ((centralUnitShift (n := n) ϖ j q.out : GeneralLinear n F) * x)) := by
      intro j q
      rw [map_smul, testEval_apply, Hecke.TestFunction.leftTranslate_apply, InvMemClass.coe_inv,
        inv_inv, sliceCut_apply, determinantOrder_centralUnitShift_mul ϖ hϖ, sliceWeight_add_mul hn,
        smul_eq_mul]
      ring
    rw [← testEval_apply, hfdef, map_smul, _root_.map_sum, smul_eq_mul]
    simp_rw [_root_.map_sum, hterm, ← Finset.mul_sum]
    ring
  refine ⟨f, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- central units act through `χ⁻¹`
    intro z hz g
    obtain ⟨b, hb⟩ := exists_scalar_of_mem_center F n z.property
    have hdz : (determinantOrder F n (z : GeneralLinear n F)).toAdd = 0 :=
      (determinantNorm_eq_one_iff _).mp hz
    have hb0 : (fieldOrderUnits F b).toAdd = 0 := by
      have h1 := determinantOrder_scalar_mul F n b 1
      rw [hb, mul_one, hdz, map_one, toAdd_one, add_zero] at h1
      have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
      exact (mul_eq_zero.mp h1.symm).resolve_left hn'
    have hbO : b ∈ FML.unitGroup F := by
      rw [← fieldOrderUnits_ker, MonoidHom.mem_ker, ← ofAdd_toAdd (fieldOrderUnits F b), hb0,
        ofAdd_zero]
    let b' : FML.unitGroup F := ⟨b, hbO⟩
    have hzb : z = GeneralLinear.scalarToCenter (b' : Fˣ) := Subtype.ext hb.symm
    have hdzg : (determinantOrder F n ((z : GeneralLinear n F) * g)).toAdd =
        (determinantOrder F n g).toAdd := by
      rw [map_mul, toAdd_mul, hdz, zero_add]
    have hsum : ∀ j : ℤ, ∑ q : FML.unitGroup F ⧸ H, (χ (centralUnitShift ϖ j q.out) : ℂ) *
          f₀ ((centralUnitShift (n := n) ϖ j q.out : GeneralLinear n F) *
            ((z : GeneralLinear n F) * g)) =
        (χ z : ℂ)⁻¹ * ∑ q : FML.unitGroup F ⧸ H, (χ (centralUnitShift ϖ j q.out) : ℂ) *
          f₀ ((centralUnitShift (n := n) ϖ j q.out : GeneralLinear n F) * g) := by
      intro j
      let Φ : FML.unitGroup F → ℂ := fun c => (χ (centralUnitShift ϖ j c) : ℂ) *
        f₀ ((centralUnitShift (n := n) ϖ j c : GeneralLinear n F) * g)
      have hΦ : ∀ c, ∀ h ∈ H, Φ (c * h) = Φ c := by
        intro c h hh
        have hhK : ((GeneralLinear.scalarToCenter (h : Fˣ) :
            Subgroup.center (GeneralLinear n F)) : GeneralLinear n F) ∈ K := hh
        change (χ (centralUnitShift ϖ j (c * h)) : ℂ) *
            f₀ ((centralUnitShift (n := n) ϖ j (c * h) : GeneralLinear n F) * g) =
          (χ (centralUnitShift ϖ j c) : ℂ) *
            f₀ ((centralUnitShift (n := n) ϖ j c : GeneralLinear n F) * g)
        rw [centralUnitShift_mul, map_mul, hχK _ hhK, mul_one, Subgroup.coe_mul,
          Subgroup.mem_center_iff.mp (GeneralLinear.scalarToCenter (h : Fˣ)).property,
          mul_assoc, hK _ hhK]
      have hterm : ∀ q : FML.unitGroup F ⧸ H, (χ (centralUnitShift ϖ j q.out) : ℂ) *
            f₀ ((centralUnitShift (n := n) ϖ j q.out : GeneralLinear n F) *
              ((z : GeneralLinear n F) * g)) =
          (χ z : ℂ)⁻¹ * Φ (q.out * b') := by
        intro q
        change _ = (χ z : ℂ)⁻¹ * ((χ (centralUnitShift ϖ j (q.out * b')) : ℂ) *
          f₀ ((centralUnitShift (n := n) ϖ j (q.out * b') : GeneralLinear n F) * g))
        have hz0 : (χ z : ℂ) ≠ 0 := Units.ne_zero _
        rw [centralUnitShift_mul, ← hzb, map_mul, Units.val_mul, Subgroup.coe_mul,
          mul_assoc ((centralUnitShift (n := n) ϖ j q.out : Subgroup.center (GeneralLinear n F)) :
            GeneralLinear n F) (z : GeneralLinear n F) g,
          eq_inv_mul_iff_mul_eq₀ hz0]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [sum_quotient_out_mul H Φ hΦ b']
    rw [hf, hf, hdzg]
    simp_rw [hsum, ← Finset.mul_sum]
    ring
  · -- vanishing on `Z · G¹` outside `G¹`
    intro z g hfg hzg
    obtain ⟨b, hb⟩ := exists_scalar_of_mem_center F n z.property
    have hsw : sliceWeight n 0 (determinantOrder F n g).toAdd ≠ 0 := by
      intro h0
      apply hfg
      rw [hf, h0, zero_mul]
    have hdiv : (determinantOrder F n g).toAdd / (n : ℤ) = 0 := by
      by_contra hc
      apply hsw
      simp [sliceWeight, hc]
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    have hk : (determinantOrder F n g).toAdd % (n : ℤ) = (determinantOrder F n g).toAdd := by
      have h1 := Int.emod_add_mul_ediv (determinantOrder F n g).toAdd n
      rw [hdiv, mul_zero, add_zero] at h1
      exact h1
    have hlo := Int.emod_nonneg (determinantOrder F n g).toAdd hn'.ne'
    have hhi := Int.emod_lt_of_pos (determinantOrder F n g).toAdd hn'
    rw [hk] at hlo hhi
    have hzg' := (determinantNorm_eq_one_iff _).mp hzg
    rw [← hb, determinantOrder_scalar_mul] at hzg'
    apply (determinantNorm_eq_one_iff g).mpr
    rcases lt_trichotomy (fieldOrderUnits F b).toAdd 0 with h | h | h
    · have : (n : ℤ) * (fieldOrderUnits F b).toAdd ≤ -n := by nlinarith
      omega
    · rw [h, mul_zero, zero_add] at hzg'
      exact hzg'
    · have : (n : ℤ) * (fieldOrderUnits F b).toAdd ≥ n := by nlinarith
      omega
  · -- distributions with central character `χ`
    intro D hD
    have hterm : ∀ j ∈ J, ∑ q : FML.unitGroup F ⧸ H, D ((χ (centralUnitShift ϖ j q.out) : ℂ) •
        Hecke.TestFunction.leftTranslate
          (((centralUnitShift (n := n) ϖ j q.out)⁻¹ : Subgroup.center (GeneralLinear n F)) :
            GeneralLinear n F) (sliceCut j f₀)) = N * D (sliceCut j f₀) := by
      intro j _
      have h1 : ∀ q : FML.unitGroup F ⧸ H, D ((χ (centralUnitShift ϖ j q.out) : ℂ) •
          Hecke.TestFunction.leftTranslate
            (((centralUnitShift (n := n) ϖ j q.out)⁻¹ : Subgroup.center (GeneralLinear n F)) :
              GeneralLinear n F) (sliceCut j f₀)) = D (sliceCut j f₀) := by
        intro q
        rw [map_smul, hD, smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← map_mul,
          mul_inv_cancel, map_one, Units.val_one, one_mul]
      simp_rw [h1]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hfdef, map_smul, _root_.map_sum]
    simp_rw [_root_.map_sum]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hN, one_mul, ← _root_.map_sum, sum_sliceCut f₀ J hJ]
  · -- distributions vanishing at the central translates of the slice cut-offs
    intro D hD
    rw [hfdef]
    simp only [map_smul, _root_.map_sum, hD, smul_zero, Finset.sum_const_zero]

end Lift

section Central

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

/-- Central elements of `GL_n(F)` act by scalars on the smooth induction of an irreducible
admissible representation of a standard Levi subgroup. -/
theorem exists_smul_smoothInduced_center (B : BlockShape n) {X : Type uV} [AddCommGroup X]
    [Module ℂ X] (Ξ : Representation ℂ (B.Levi F) X) (hΞ : IsAdmissible Ξ)
    (hirr : Ξ.IsIrreducible) (z : Subgroup.center (GeneralLinear n F)) :
    ∃ c : ℂ, ∀ f, Induction.smoothInduced (B.parabolic F) (Ξ.comp (B.leviProjection F))
      (z : GeneralLinear n F) f = c • f := by
  let m := B.centerToLeviCenter F z
  let T : Ξ.IntertwiningMap Ξ :=
    { toLinearMap := Ξ m
      isIntertwining' := fun g => by
        change Ξ ↑m * Ξ g = Ξ g * Ξ ↑m
        rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp m.property g] }
  obtain ⟨c, hc, -⟩ := admissibleSchur_scalarEndomorphism Ξ hΞ hirr T
  refine ⟨c, fun f => ?_⟩
  refine Induction.smoothInduced_central_apply (B.parabolic F) (Ξ.comp (B.leviProjection F))
    (B.centerToParabolic F z) (fun g => (Subgroup.mem_center_iff.mp z.property g).symm) c
    (fun v => ?_) f
  have := congrArg (fun S : Ξ.IntertwiningMap Ξ => S.toLinearMap v) hc
  exact this

end Central

section Reduction

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- The characters of admissible proper parabolic inductions from irreducible
admissible representations of the standard Levi subgroups vanish at `f`. -/
def ProperInducedCharactersVanish {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ}
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
    [TotallyDisconnectedSpace (GeneralLinear n F)]
    (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure]
    (f : SchwartzBruhat (GeneralLinear n F)) : Prop :=
  ∀ B : BlockShape n, 2 ≤ B.length →
    ∀ (X : Type uV) [AddCommGroup X] [Module ℂ X] (Ξ : Representation ℂ (B.Levi F) X),
      IsAdmissible Ξ → Ξ.IsIrreducible →
      ∀ h : IsAdmissible (Induction.smoothInduced (B.parabolic F) (Ξ.comp (B.leviProjection F))),
        Character.distribution μ _ h f = 0

/-- A pseudo-coefficient on which proper induced characters vanish can be normalized on
determinant slices while preserving both character properties. -/
def DeterminantSlicePseudoCoefficientNormalizationStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ), 0 < n →
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure]
      (V : Type uV) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GeneralLinear n F) V)
      (hπ : IsAdmissible π), π.IsIrreducible →
    ∀ (χ : Subgroup.center (GeneralLinear n F) →* ℂˣ) (f₀ : SchwartzBruhat (GeneralLinear n F)),
      IsPseudoCoefficient μ χ π hπ f₀ → ProperInducedCharactersVanish.{u, uV} μ f₀ →
      ∃ f : SchwartzBruhat (GeneralLinear n F),
        IsPseudoCoefficient μ χ π hπ f ∧ ProperInducedCharactersVanish.{u, uV} μ f ∧
          IsDeterminantSliceNormalized χ ⇑f

/-- `DeterminantSlicePseudoCoefficientExistenceStatement` follows from
`CuspidalPseudoCoefficientExistenceStatement` and `DeterminantSliceEllipticNonvanishingStatement`,
at the same universe parameters (Henniart–Lemaire 2011, II.5.14, Proposition 2, and II.6.7, for
`E = F` and `σ = 1`). -/
def DeterminantSlicePseudoCoefficientReductionStatement : Prop :=
  CuspidalPseudoCoefficientExistenceStatement.{u, uV} →
    DeterminantSliceEllipticNonvanishingStatement.{u, uV} →
      DeterminantSlicePseudoCoefficientExistenceStatement.{u, uV}

/-- Choose an open subgroup fixing a nonzero vector of `π` and under which `f₀` is
left invariant. The slice-normalized average preserves the characters with central
character `χ`. Proper induced characters vanish at every central translate of a
slice cutoff of `f₀`, so they vanish at the average as well. -/
theorem determinantSlicePseudoCoefficientNormalization :
    DeterminantSlicePseudoCoefficientNormalizationStatement.{u, uV} := by
  intro F _ _ _ _ n hn
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  intro μ _ V _ _ π hπ hirr χ f₀ ha₀ hb₀
  have hχ := ha₀.1
  -- an open subgroup fixing a nonzero vector, under which `f₀` is left invariant
  have : Nontrivial V := by
    let := hirr
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear n F)) π.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨Kv, hKv⟩ := hπ.1 v
  obtain ⟨K, hKle, -, hKf⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance _ {f₀} Kv
  have hK : ∀ k ∈ K, ∀ x, f₀ (k * x) = f₀ x := fun k hk x =>
    (hKf f₀ (Finset.mem_singleton_self _)).1 ⟨k, hk⟩ x
  have hχK : ∀ z : Subgroup.center (GeneralLinear n F), (z : GeneralLinear n F) ∈ K →
      χ z = 1 := by
    intro z hz
    have h1 : π z v = v := hKv ⟨(z : GeneralLinear n F), hKle hz⟩
    rw [hχ z v] at h1
    have h2 : ((χ z : ℂ) - 1) • v = 0 := by rw [sub_smul, h1, one_smul, sub_self]
    have h3 : (χ z : ℂ) - 1 = 0 := (smul_eq_zero.mp h2).resolve_right hv
    exact Units.ext (by rw [Units.val_one]; exact sub_eq_zero.mp h3)
  obtain ⟨f, hnorm, hT1, hT2⟩ := exists_sliceNormalized_average hn χ f₀ K hK hχK
  have ha : IsPseudoCoefficient μ χ π hπ f := by
    refine ⟨ha₀.1, ?_, fun V' _ _ π' hπ' hi ht hc hne => ?_⟩
    · rw [hT1 _ (fun z h => distribution_leftTranslate_of_smul μ π hπ z (χ z) (hχ z) h)]
      exact ha₀.2.1
    · rw [hT1 _ (fun z h => distribution_leftTranslate_of_smul μ π' hπ' z (χ z) (hc z) h)]
      exact ha₀.2.2 V' π' hπ' hi ht hc hne
  have hb : ProperInducedCharactersVanish.{u, uV} μ f := by
    intro B hB X _ _ Ξ hΞ hiΞ h
    apply hT2
    intro z j
    obtain ⟨c, hc⟩ := exists_smul_smoothInduced_center B Ξ hΞ hiΞ z
    rw [distribution_leftTranslate_of_smul μ _ h _ c hc, sliceCut,
      distribution_smoothInduced_degreeWeight_eq_zero μ B Ξ hΞ hiΞ h f₀
        (fun Ξ' a b h' => hb₀ B hB X Ξ' a b h') (sliceWeight n j), mul_zero]
  exact ⟨f, ha, hb, hnorm⟩

/-- Normalize a cuspidal pseudo-coefficient on determinant slices and apply the elliptic
nonvanishing premise to the resulting function. -/
theorem determinantSlicePseudoCoefficientReduction :
    DeterminantSlicePseudoCoefficientReductionStatement.{u, uV} := by
  intro hC hD F _ _ _ _ _ n hn
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  intro V _ _ π hπ hirr hsq χ hχ μ _
  obtain ⟨f₀, ha₀, hb₀, -, -⟩ := hC F n hn V π hπ hirr hsq χ hχ μ
  obtain ⟨f, ha, hb, hnorm⟩ :=
    determinantSlicePseudoCoefficientNormalization F n hn μ V π hπ hirr χ f₀ ha₀ hb₀
  exact ⟨f, ha, hb, hnorm, hD F n hn V π hπ hirr hsq χ hχ μ f ha hb hnorm⟩

end Reduction

end Langlands.BaseChange
