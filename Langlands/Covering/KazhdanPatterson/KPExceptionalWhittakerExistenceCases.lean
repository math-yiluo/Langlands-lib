import Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerExistenceStatement
import Langlands.Covering.KazhdanPatterson.KPIntertwinerNonvanishing
import Langlands.Covering.KazhdanPatterson.KPExceptionalImageJacquet
import Langlands.Covering.KazhdanPatterson.KPFiniteBlockComparisons
import Langlands.Covering.KazhdanPatterson.KPScalarIntertwiner
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesInterpolation
import Langlands.Covering.KazhdanPatterson.KPSphericalRankOne

/-! # Cases of Corollary II.2.6 of Kazhdan–Patterson

Kazhdan and Patterson (Metaplectic forms, §II.2, Corollary II.2.6, p. 127) state that over every
nonarchimedean local field containing the `n`-th roots of unity the exceptional representations of
the parameter `c` cover of `GL_{r+1}` have a nonzero Whittaker functional when the number
`N = kpFreeDotOrbitImageCount (r + 1) n c` of Theorem I.3.5 is positive, and a unique one up to
scalars when `N = 1` (`KPExceptionalWhittakerExistenceStatement`). This module proves two cases.

* `kpExceptionalWhittakerExistence_of_dimensionStatement`: Theorem I.3.5
  (`KPExceptionalWhittakerDimensionStatement`, dimension equal to `N` when `|n|_F = 1`) gives the
  conclusion at every cover of the statement with `|n|_F = 1`.
* `kpExceptionalWhittakerExistenceAtCover_rankZero`: for `GL_1` the conclusion holds in every
  residue characteristic. The lifted unipotent group is trivial, so every linear form is a
  Whittaker functional; the image of the standard intertwiner is nonzero; and `N = 1` forces
  `n ∣ 2c`, which makes the cover commutative, so that the principal series is a line.
-/

noncomputable section

open MeasureTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)
open HarmonicAnalysis (UnitaryAdditiveCharacter)

attribute [local instance] trivialCoefficientAction

universe u

section Reduction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v}

theorem kpExceptionalWhittakerExistenceAtCover_of_dimensionAtCover
    (h : KPExceptionalWhittakerDimensionAtCover σ H c hn hA hσ) :
    KPExceptionalWhittakerExistenceAtCover σ H c hn hA hσ := by
  intro D ε P hP g hg _ μ hμ I hI ψ
  have e := h D ε P hP g hg μ hμ I hI ψ
  refine ⟨fun hN => ?_, fun hN => ?_⟩
  · rw [e]
    exact_mod_cast hN
  · rw [e, hN]
    exact Nat.cast_one

end Reduction

section RankOneCount

/-- For `R = 1`, `N = 1` forces `n ∣ 2c`. -/
theorem dvd_two_mul_of_kpFreeDotOrbitImageCount_one_eq_one {n : ℕ} {c : ℤ}
    (h : kpFreeDotOrbitImageCount 1 n c = 1) : (n : ℤ) ∣ 2 * c := by
  have hfree : ∀ m : Fin 1 → ℤ, IsKPFreeDotOrbit n m := fun _ w _ => Subsingleton.elim w 1
  let x : {m : Fin 1 → ℤ // IsKPFreeDotOrbit n m} := ⟨0, hfree 0⟩
  let y : {m : Fin 1 → ℤ // IsKPFreeDotOrbit n m} := ⟨1, hfree 1⟩
  have hsub : Subsingleton (Quot (KPDotOrbitImageRel (r := 1) n c)) :=
    (Nat.card_eq_one_iff_unique.mp h).1
  have hxy : Quot.mk (KPDotOrbitImageRel (r := 1) n c) x = Quot.mk _ y := Subsingleton.elim _ _
  have key : ∀ a b, Relation.EqvGen (KPDotOrbitImageRel (r := 1) n c) a b →
      (n : ℤ) ∣ 2 * c * (b.val 0 - a.val 0) := by
    intro a b hab
    induction hab with
    | rel a b hr =>
      obtain ⟨w, hw⟩ := hr
      have h0 := hw 0
      have hd : kpDotAction w a.val 0 = a.val 0 := by
        simp [kpDotAction, Subsingleton.elim (w.symm 0) 0]
      simp only [Pi.sub_apply, Fin.sum_univ_one, hd] at h0
      have he : 2 * c * (b.val 0 - a.val 0) =
          -((b.val 0 - a.val 0) - (2 * c + 1) * (b.val 0 - a.val 0)) := by ring
      rw [he]
      exact dvd_neg.mpr h0
    | refl a => simp
    | symm a b _ ih =>
      have he : 2 * c * (a.val 0 - b.val 0) = -(2 * c * (b.val 0 - a.val 0)) := by ring
      rw [he]
      exact dvd_neg.mpr ih
    | trans a b d _ _ ih1 ih2 =>
      have he : 2 * c * (d.val 0 - a.val 0) =
          2 * c * (b.val 0 - a.val 0) + 2 * c * (d.val 0 - b.val 0) := by ring
      rw [he]
      exact dvd_add ih1 ih2
  have hk := key x y (Quot.eqvGen_exact hxy)
  simpa [x, y] using hk

end RankOneCount

section RankZero

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (0 + 1) F) (rootsOfUnity n F)}
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- For `GL_1` the lifted upper unipotent group is trivial. -/
theorem eq_one_of_mem_kpWhittakerSubgroup_rankZero {x : σ.Extension}
    (hx : x ∈ kpWhittakerSubgroup σ D hn) : x = 1 := by
  rw [kpWhittakerSubgroup_eq_range] at hx
  obtain ⟨u, rfl⟩ := hx
  have hu : u = 1 := by
    obtain ⟨g, hg⟩ := u
    have h : g ∈ GeneralLinear.upperUnipotent (0 + 1) F := by
      rwa [BlockShape.singletons_unipotentSubgroup] at hg
    have : g = 1 := by
      ext i j
      fin_cases i; fin_cases j
      exact h.2 0
    subst this
    rfl
  rw [hu, map_one]

/-- For `GL_1` every linear form is a Whittaker functional. -/
theorem kpWhittakerFunctionals_rankZero_eq_top (ψ : UnitaryAdditiveCharacter F) {V : Type*}
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ σ.Extension V) :
    kpWhittakerFunctionals σ D hn ψ ρ = ⊤ := by
  rw [eq_top_iff]
  intro ℓ _
  rw [mem_kpWhittakerFunctionals]
  intro x v
  have hx : x = 1 := Subtype.ext (eq_one_of_mem_kpWhittakerSubgroup_rankZero D hn x.property)
  subst hx
  simp

/-- For `GL_1` the image of a nonzero intertwiner has a nonzero Whittaker functional. -/
theorem rank_kpWhittakerFunctionals_image_pos_rankZero
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {P Q : KPPrincipalSeriesCharacter σ D ε}
    {I : KPPrincipalSeriesIntertwiner hn P Q} (hI : I ≠ 0) (ψ : UnitaryAdditiveCharacter F) :
    letI := D.topology
    0 < Module.rank ℂ (kpWhittakerFunctionals σ D hn ψ
      (kpPrincipalSeriesIntertwinerImage hn I).obj.representation) := by
  let _ := D.topology
  have := nontrivial_kpPrincipalSeriesIntertwinerImage hn hI
  rw [kpWhittakerFunctionals_rankZero_eq_top, rank_top]
  exact rank_pos

end RankZero

section RankZeroCommutative

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (0 + 1) F) (rootsOfUnity n F)}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Every element of `GL_1` is the diagonal matrix of its determinant. -/
theorem eq_diagonalUnits_det_rankZero (g : GeneralLinear (0 + 1) F) :
    g = diagonalUnits (fun _ => Matrix.GeneralLinearGroup.det g) := by
  ext i j
  fin_cases i; fin_cases j
  simp [diagonalUnits, Matrix.det_unique]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- When `n ∣ 2c`, the cover of `GL_1` whose cocycle on the torus is the Kazhdan–Patterson
pairing with parameter `c` for a skew-symmetric `H` is commutative. -/
theorem extension_mul_comm_rankZero {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
    (hskew : ∀ a b : Fˣ, H b a = (H a b)⁻¹)
    (hσ : ∀ t v : Fin (0 + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hc : (n : ℤ) ∣ 2 * c) (x y : σ.Extension) : x * y = y * x := by
  set a := Matrix.GeneralLinearGroup.det x.right
  set b := Matrix.GeneralLinearGroup.det y.right
  have hx : x.right = diagonalUnits (fun _ => a) := eq_diagonalUnits_det_rankZero _
  have hy : y.right = diagonalUnits (fun _ => b) := eq_diagonalUnits_det_rankZero _
  have hpair (a b : Fˣ) : σ (diagonalUnits (fun _ => a), diagonalUnits (fun _ => b)) = H a b ^ c := by
    rw [hσ, torusPairing_apply, Finset.filter_false_of_mem (fun ij _ h => by
      have := ij.1.isLt; have := ij.2.isLt; rw [Fin.lt_def] at h; omega)]
    simp
  have hz (z : rootsOfUnity n F) : z ^ c = z⁻¹ ^ c := by
    have hn1 : z ^ (n : ℤ) = 1 := by
      rw [zpow_natCast]
      exact Subtype.ext ((mem_rootsOfUnity n (z : Fˣ)).mp z.property)
    obtain ⟨k, hk⟩ := hc
    have h2 : z ^ (2 * c) = 1 := by rw [hk, zpow_mul, hn1, one_zpow]
    calc z ^ c = z ^ (-c + 2 * c) := by congr 1; ring
      _ = z⁻¹ ^ c := by rw [zpow_add, h2, mul_one, inv_zpow']
  apply NormalizedTwoCocycle.Extension.ext
  · change x.left * y.left * σ (x.right, y.right) = y.left * x.left * σ (y.right, x.right)
    rw [hx, hy, hpair, hpair, hskew a b, ← hz, mul_comm x.left]
  · change x.right * y.right = y.right * x.right
    rw [hx, hy, ← map_mul, ← map_mul]
    congr 1
    funext _
    exact mul_comm _ _

end RankZeroCommutative

section ImageScalarValue

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} (hn : (n : F) ≠ 0)
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- On the image of an intertwiner `I` between principal series, the linear form taking a vector
to its scalar value at the identity (`KPPrincipalSeriesCharacter.scalarValue` at `1`, as a vector
of the target principal series). -/
def kpImageScalarValueOne {P Q : KPPrincipalSeriesCharacter σ D ε}
    (I : KPPrincipalSeriesIntertwiner hn P Q) :
    letI := D.topology
    (kpPrincipalSeriesIntertwinerImage hn I).obj →ₗ[ℂ] ℂ :=
  letI := D.topology
  (Q.scalarValueLinear hn 1).comp
    (SmoothRep.hom ((Q.principalSeries hn).obj.subtype I.range)).toLinearMap

end ImageScalarValue

section RankZeroLine

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (0 + 1) F) (rootsOfUnity n F)}
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- On a commutative cover of `GL_1` the inducing subgroup is the whole cover, so a vector of the
principal series is determined by its scalar value at the identity. -/
theorem scalarValue_one_injective_of_commute_rankZero
    (hcomm : ∀ x y : σ.Extension, x * y = y * x) (Q : KPPrincipalSeriesCharacter σ D ε) :
    letI := D.topology
    Function.Injective (fun f : (Q.principalSeries hn).obj => Q.scalarValue hn f 1) := by
  let _ := D.topology
  have hM (x : σ.Extension) : x ∈ leviPreimage (BlockShape.singletons (0 + 1)) σ :=
    mem_leviPreimage_of_projection_eq_diagonalUnits (eq_diagonalUnits_det_rankZero _)
  have hΩ (m : leviPreimage (BlockShape.singletons (0 + 1)) σ) : m ∈ Q.subgroup := by
    rw [← (GroupTheory.isMaximalCommutative_iff_centralizer_eq Q.subgroup).mp Q.maximal]
    exact Subgroup.mem_centralizer_iff.mpr fun y _ => Subtype.ext (hcomm _ _)
  intro f f' he
  apply Q.scalarValue_injective hn
  funext x
  have h := Q.scalarValue_mul hn f ⟨⟨x, hM x⟩, hΩ _⟩ 1
  have h' := Q.scalarValue_mul hn f' ⟨⟨x, hM x⟩, hΩ _⟩ 1
  simp only [mul_one] at h h'
  rw [h, h']
  congr 1

/-- On a commutative cover of `GL_1`, the image of a nonzero intertwiner between principal series
has a one-dimensional space of Whittaker functionals. -/
theorem rank_kpWhittakerFunctionals_image_eq_one_of_commute_rankZero
    (hcomm : ∀ x y : σ.Extension, x * y = y * x) {P Q : KPPrincipalSeriesCharacter σ D ε}
    {I : KPPrincipalSeriesIntertwiner hn P Q} (hI : I ≠ 0) (ψ : UnitaryAdditiveCharacter F) :
    letI := D.topology
    Module.rank ℂ (kpWhittakerFunctionals σ D hn ψ
      (kpPrincipalSeriesIntertwinerImage hn I).obj.representation) = 1 := by
  let _ := D.topology
  have := nontrivial_kpPrincipalSeriesIntertwinerImage hn hI
  rw [kpWhittakerFunctionals_rankZero_eq_top, rank_top]
  let L := kpImageScalarValueOne hn I
  have hL : Function.Injective L :=
    (scalarValue_one_injective_of_commute_rankZero D hn hcomm Q).comp
      ((Q.principalSeries hn).obj.subtype_injective I.range)
  have : FiniteDimensional ℂ (kpPrincipalSeriesIntertwinerImage hn I).obj :=
    FiniteDimensional.of_injective L hL
  have h1 : Module.finrank ℂ (kpPrincipalSeriesIntertwinerImage hn I).obj = 1 :=
    le_antisymm ((LinearMap.finrank_le_finrank_of_injective hL).trans_eq (Module.finrank_self ℂ))
      Module.finrank_pos
  rw [Module.dual_rank_eq, ← Module.finrank_eq_rank, h1]
  simp

end RankZeroLine

section Assembly

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Kazhdan–Patterson, Corollary II.2.6, for the covers of `GL_1`, in every residue
characteristic: at every cover of `GL_1` whose cocycle on the torus is the Kazhdan–Patterson
pairing for the Hilbert symbol or its inverse, the space of Whittaker functionals on every
exceptional representation is nonzero, and it has dimension `1` when
`kpFreeDotOrbitImageCount 1 n c = 1`. -/
theorem kpExceptionalWhittakerExistenceAtCover_rankZero {n : ℕ} [NeZero n]
    (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0) {H : Fˣ →* Fˣ →* rootsOfUnity n F}
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    {c : ℤ} {σ : CentralTwoCocycle (GeneralLinear (0 + 1) F) (rootsOfUnity n F)}
    {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
    (hσ : ∀ t v : Fin (0 + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v) :
    KPExceptionalWhittakerExistenceAtCover σ H c hn hA hσ := by
  intro D ε P hP g hg _ μ hμ I hI ψ
  have hI0 : I ≠ 0 := HasKPIntertwiningIntegral.ne_zero hn hμ hI
  refine ⟨fun _ => rank_kpWhittakerFunctionals_image_pos_rankZero D hn hI0 ψ, fun hN => ?_⟩
  exact rank_kpWhittakerFunctionals_image_eq_one_of_commute_rankZero D hn
    (extension_mul_comm_rankZero (kpHilbertPairing_skew hζ H hH) hσ
      (dvd_two_mul_of_kpFreeDotOrbitImageCount_one_eq_one hN)) hI0 ψ

/-- Kazhdan–Patterson, Theorem I.3.5 implies Corollary II.2.6 when the residue characteristic
does not divide `n` (`|n| = 1`), at the covers of the statement. -/
theorem kpExceptionalWhittakerExistence_of_dimensionStatement
    (h : KPExceptionalWhittakerDimensionStatement.{u}) (r n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (c : ℤ)
    (hc : (typeASteinbergProjection (r + 1) F).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) F))
    (ψ : (typeASteinbergProjection (r + 1) F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y)
    (hres : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1) :
    let hA (a : rootsOfUnity n F) : a ^ n = 1 :=
      Subtype.ext ((mem_rootsOfUnity n (a : Fˣ)).mp a.property)
    let σ := steinbergKPCocycle hc ψ n hn hA H c
    ∀ hσ, KPExceptionalWhittakerExistenceAtCover σ H c hn hA hσ := by
  intro hA σ hσ
  exact kpExceptionalWhittakerExistenceAtCover_of_dimensionAtCover
    (h F r n hζ hn H hH c hc ψ hψ hres hσ)

end Assembly

end Langlands.KazhdanPatterson
