import Langlands.Shimura.Unitary.UnitaryRestrictedSphericalMatchingStatement
import Langlands.Shimura.Unitary.UnitarySphericalParameterUniquenessStatement
import Langlands.Shimura.Unitary.SimilitudeAffinePointTopology

/-! # Restriction of similitude principal series to the unitary group

Let `D` be a central simple unitary datum, `p` a finite place of `ℚ` and `c` a standard
unramified chart of the similitude group `G` at `p`, with diagonal torus `T = c.torus`. This
file proves:

* `UnramifiedChart.multiplierTorusPoint`: every `g ∈ G(ℚ_p)` has a point of `T` with the same
  multiplier, built from the determinants of the matrix coordinates of `g`;
* `exists_torus_mul_unitaryLocalInclusion`: hence `G(ℚ_p) = T · G₀(ℚ_p)`, with `G₀` the
  unitary group;
* `continuous_unitaryLocalInclusion`: the inclusion `G₀(ℚ_p) → G(ℚ_p)` is continuous;
* `restrictPrincipalSeries` and `restrictPrincipalSeries_injective`: restriction of functions
  embeds the restriction to `G₀(ℚ_p)` of the unramified principal series `c.principalSeries ξ`
  into the unramified principal series of `G₀(ℚ_p)` attached to the restriction of `ξ`;
* `unitaryRestrictedSphericalMatching_of_parameterUniqueness`:
  `UnitaryRestrictedSphericalMatchingStatement` follows from
  `UnitarySphericalParameterUniquenessStatement`.

See `UnitaryRestrictedSphericalMatchingReduction.md`.
-/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry IsDedekindDomain
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.KottwitzUnramified

open Langlands.Global.AdelicFunctoriality

variable {E K A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {σ : SecondKindInvolution E K A} {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}
  (c : UnramifiedChart σ p n)

/-- The conjugations of a standard chart fix the rational scalars `ℚ_p`. -/
theorem UnramifiedChart.conj_completionMap (w : FinitePlacesAbove K p) (k : Fin n)
    (s : p.adicCompletion ℚ) :
    c.conj w (FiniteExtension.completionMap p (placeConj (E := E) p w).1 s) =
      FiniteExtension.completionMap p w.1 s := by
  set x := chartEquiv c.charts
    (algebraMap (p.adicCompletion ℚ) (p.adicCompletion ℚ ⊗[ℚ] A) s) with hxdef
  have hx : transportedInvolution σ c.charts x = x := by
    simp only [hxdef, transportedInvolution, RingEquiv.symm_apply_apply,
      AlgebraInvolution.apply_algebraMap]
  have h := c.involution_eq x w k k
  rw [hx] at h
  simp only [hxdef, chartEquiv_algebraMap, Matrix.algebraMap_eq_diagonal,
    Matrix.diagonal_apply_eq, Algebra.algebraMap_self, RingHom.id_apply,
    Pi.algebraMap_apply] at h
  exact h.symm

/-- The determinant of the transported involution: `det θ(x)_w = c_w (det x_{w̄})`. -/
theorem UnramifiedChart.det_transportedInvolution (x : MatrixProduct K p n)
    (w : FinitePlacesAbove K p) :
    (transportedInvolution σ c.charts x w).det =
      c.conj w (x (placeConj (E := E) p w)).det := by
  have h : transportedInvolution σ c.charts x w =
      (((x (placeConj (E := E) p w)).map (c.conj w)).transpose).submatrix
        Fin.revPerm Fin.revPerm := by
    ext k l
    simp [c.transportedInvolution_apply]
  rw [h, Matrix.det_submatrix_equiv_self, Matrix.det_transpose, RingHom.map_det]
  rfl

/-- A subquotient of `ρ` is a subquotient of every representation into which `ρ` embeds. -/
theorem IsSubquotientOf.of_injective {k : Type*} [Field k] {G : Type*} [Group G]
    {V V' W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
    [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {ρ' : Representation k G V'} {π : Representation k G W}
    (φ : ρ.IntertwiningMap ρ') (hφ : Function.Injective φ.toLinearMap)
    (h : IsSubquotientOf ρ π) : IsSubquotientOf ρ' π := by
  obtain ⟨S, f, hf⟩ := h
  let S' : Subrepresentation ρ' :=
    { toSubmodule := S.toSubmodule.map φ.toLinearMap
      apply_mem_toSubmodule := by
        rintro g _ ⟨v, hv, rfl⟩
        exact ⟨ρ g v, S.apply_mem_toSubmodule g hv,
          Representation.IntertwiningMap.isIntertwining _ _ φ g v⟩ }
  let e : S.toSubmodule ≃ₗ[k] S'.toSubmodule :=
    Submodule.equivMapOfInjective φ.toLinearMap hφ S.toSubmodule
  refine ⟨S', ⟨f.toLinearMap ∘ₗ e.symm.toLinearMap, fun g => ?_⟩, ?_⟩
  · ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    have he : S'.toRepresentation g (e x) = e (S.toRepresentation g x) :=
      Subtype.ext (Representation.IntertwiningMap.isIntertwining _ _ φ g x).symm
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, LinearEquiv.symm_apply_apply]
    exact Representation.IntertwiningMap.isIntertwining _ _ f g x
  · intro y
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨e x, by simp⟩

section TorusFactor

variable (φ : PlaceCharts K A p n)

/-- The rational scalar `ν ∈ ℚ_p` read in the completion `K_w`. -/
abbrev placeScalar (w : FinitePlacesAbove K p) (s : p.adicCompletion ℚ) : w.1.adicCompletion K :=
  FiniteExtension.completionMap p w.1 s

/-- The diagonal entries of a point of the diagonal torus with the multiplier `ν` of `g`:
`ν` at the positions `k` before the middle (`k < n - 1 - k`), `1` after it, and at the middle
position of odd `n` the entry `det(g_w) ν^{-(n-1)/2}`. -/
def torusFactorEntry (g : LocalPoints σ p) (w : FinitePlacesAbove K p) (k : Fin n) :
    w.1.adicCompletion K :=
  if (k : ℕ) < (Fin.rev k : ℕ) then placeScalar w (g.1.2 : p.adicCompletion ℚ)
  else if (Fin.rev k : ℕ) < k then 1
  else ((pointUnit φ g : MatrixProduct K p n) w).det *
    (placeScalar w (g.1.2 : p.adicCompletion ℚ))⁻¹ ^ (n / 2)

theorem placeScalar_multiplier_ne_zero (g : LocalPoints σ p) (w : FinitePlacesAbove K p) :
    placeScalar w (g.1.2 : p.adicCompletion ℚ) ≠ 0 :=
  (map_ne_zero _).mpr g.1.2.ne_zero

theorem det_pointUnit_ne_zero (g : LocalPoints σ p) (w : FinitePlacesAbove K p) :
    ((pointUnit φ g : MatrixProduct K p n) w).det ≠ 0 := by
  have hu : IsUnit ((pointUnit φ g : MatrixProduct K p n) w) :=
    (pointUnit φ g).isUnit.map (Pi.evalRingHom _ w)
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

theorem torusFactorEntry_ne_zero (g : LocalPoints σ p) (w : FinitePlacesAbove K p) (k : Fin n) :
    torusFactorEntry φ g w k ≠ 0 := by
  have h1 := placeScalar_multiplier_ne_zero g w
  have h2 := det_pointUnit_ne_zero φ g w
  unfold torusFactorEntry
  split_ifs
  · exact h1
  · exact one_ne_zero
  · exact mul_ne_zero h2 (pow_ne_zero _ (inv_ne_zero h1))

/-- The diagonal unit with entries `torusFactorEntry`. -/
def torusFactorUnit (g : LocalPoints σ p) : (MatrixProduct K p n)ˣ where
  val := fun w => Matrix.diagonal (torusFactorEntry φ g w)
  inv := fun w => Matrix.diagonal fun k => (torusFactorEntry φ g w k)⁻¹
  val_inv := by
    funext w
    rw [Pi.mul_apply, Matrix.diagonal_mul_diagonal, Pi.one_apply,
      show (fun k => torusFactorEntry φ g w k * (torusFactorEntry φ g w k)⁻¹) = fun _ => 1 from
        funext fun k => mul_inv_cancel₀ (torusFactorEntry_ne_zero φ g w k)]
    exact Matrix.diagonal_one
  inv_val := by
    funext w
    rw [Pi.mul_apply, Matrix.diagonal_mul_diagonal, Pi.one_apply,
      show (fun k => (torusFactorEntry φ g w k)⁻¹ * torusFactorEntry φ g w k) = fun _ => 1 from
        funext fun k => inv_mul_cancel₀ (torusFactorEntry_ne_zero φ g w k)]
    exact Matrix.diagonal_one

/-- The transported involution of a diagonal family is diagonal:
`θ(diag(e))_w = diag(k ↦ c_w(e_{w̄}(n - 1 - k)))`. -/
theorem UnramifiedChart.transportedInvolution_diagonal
    (e : ∀ w : FinitePlacesAbove K p, Fin n → w.1.adicCompletion K) (w : FinitePlacesAbove K p) :
    transportedInvolution σ c.charts (fun w => Matrix.diagonal (e w)) w =
      Matrix.diagonal fun k => c.conj w (e (placeConj (E := E) p w) (Fin.rev k)) := by
  ext k l
  rw [c.transportedInvolution_apply]
  by_cases h : k = l
  · subst h
    simp
  · have h' : Fin.rev l ≠ Fin.rev k := fun e => h (Fin.rev_injective e).symm
    rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h', map_zero]

/-- The determinant form of the similitude equation at a place:
`det(g_w) · c_w(det g_{w̄}) = ν^n`. -/
theorem UnramifiedChart.det_mul_conj_det (g : LocalPoints σ p) (w : FinitePlacesAbove K p) :
    ((pointUnit c.charts g : MatrixProduct K p n) w).det *
        c.conj w ((pointUnit c.charts g : MatrixProduct K p n) (placeConj (E := E) p w)).det =
      placeScalar w (g.1.2 : p.adicCompletion ℚ) ^ n := by
  have h := congrFun (pointUnit_similitude c.charts g) w
  rw [Pi.mul_apply, chartEquiv_algebraMap] at h
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, c.det_transportedInvolution] at hd
  simp only [Matrix.algebraMap_eq_diagonal, Matrix.det_diagonal, Pi.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hd
  exact hd

/-- The entries of the torus factor satisfy the similitude equation with multiplier `ν`. -/
theorem UnramifiedChart.torusFactorEntry_mul_conj (g : LocalPoints σ p)
    (w : FinitePlacesAbove K p) (k : Fin n) :
    torusFactorEntry c.charts g w k *
        c.conj w (torusFactorEntry c.charts g (placeConj (E := E) p w) (Fin.rev k)) =
      placeScalar w (g.1.2 : p.adicCompletion ℚ) := by
  have hrev : ((Fin.rev k : Fin n) : ℕ) = n - (k + 1) := Fin.val_rev k
  have hconj := c.conj_completionMap w k (g.1.2 : p.adicCompletion ℚ)
  unfold torusFactorEntry
  rw [Fin.rev_rev]
  by_cases h1 : (k : ℕ) < (Fin.rev k : ℕ)
  · rw [ite_eq_left h1, ite_eq_right (not_lt.mpr h1.le), ite_eq_left h1, map_one, mul_one]
  · by_cases h2 : (Fin.rev k : ℕ) < k
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2, one_mul]
      exact hconj
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right h1, map_mul, map_pow, map_inv₀, hconj]
      have hn : n = 2 * k + 1 := by omega
      have hk : n / 2 = k := by omega
      have hdet := c.det_mul_conj_det g w
      have hν := placeScalar_multiplier_ne_zero g w
      have hpow : placeScalar w (g.1.2 : p.adicCompletion ℚ) ^ n =
          placeScalar w (g.1.2 : p.adicCompletion ℚ) ^ (2 * (k : ℕ) + 1) := congrArg _ hn
      rw [hpow] at hdet
      rw [hk]
      calc _ = ((pointUnit c.charts g : MatrixProduct K p n) w).det *
              c.conj w ((pointUnit c.charts g : MatrixProduct K p n)
                (placeConj (E := E) p w)).det *
              ((placeScalar w (g.1.2 : p.adicCompletion ℚ))⁻¹ ^ (k : ℕ)) ^ 2 := by
            unfold placeScalar
            ring
        _ = _ := by
          rw [hdet, inv_pow, inv_pow, ← pow_mul, mul_comm (k : ℕ) 2, pow_succ,
            mul_comm (_ ^ (2 * (k : ℕ))) _, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hν),
            mul_one]

/-- The similitude equation of the torus factor. -/
theorem UnramifiedChart.torusFactorUnit_similitude (g : LocalPoints σ p) :
    (torusFactorUnit c.charts g : MatrixProduct K p n) *
        transportedInvolution σ c.charts (torusFactorUnit c.charts g) =
      chartEquiv c.charts (algebraMap (p.adicCompletion ℚ) (p.adicCompletion ℚ ⊗[ℚ] A)
        (g.1.2 : p.adicCompletion ℚ)) := by
  funext w
  rw [Pi.mul_apply, chartEquiv_algebraMap]
  change Matrix.diagonal (torusFactorEntry c.charts g w) *
    transportedInvolution σ c.charts (fun w => Matrix.diagonal (torusFactorEntry c.charts g w)) w = _
  rw [c.transportedInvolution_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.algebraMap_eq_diagonal]
  congr 1
  funext k
  exact c.torusFactorEntry_mul_conj g w k

/-- **A point of the diagonal torus with the multiplier of `g`.** -/
def UnramifiedChart.multiplierTorusPoint (g : LocalPoints σ p) : c.torus :=
  ⟨mkPoint c.charts (torusFactorUnit c.charts g) g.1.2 (c.torusFactorUnit_similitude g), by
    rw [c.mem_torus_iff, pointUnit_mkPoint]
    intro w
    exact Matrix.isDiag_diagonal _⟩

theorem UnramifiedChart.multiplierTorusPoint_multiplier (g : LocalPoints σ p) :
    (c.multiplierTorusPoint g : LocalPoints σ p).1.2 = g.1.2 := rfl

end TorusFactor

end Langlands.Shimura.KottwitzUnramified

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.KottwitzUnramified

variable {E K A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

/-- **The inclusion `G₀(ℚ_p) → G(ℚ_p)` is continuous**: it is composition with the scheme
inclusion `rationalUnitaryInclusion`, followed by the homeomorphism of the affine points of
the similitude group scheme with the similitudes. -/
theorem continuous_unitaryLocalInclusion (p : Langlands.Global.FinitePlace ℚ) :
    Continuous (D.unitaryLocalInclusion p) := by
  have h := (AlgebraInvolution.SchemeModel.affinePointsContinuousEquiv D.rationalBasis
      D.toSecondKindInvolution.rationalInvolution (p.adicCompletion ℚ)).continuous.comp
    (D.rationalUnitaryGroupScheme.continuous_affinePointPostcomp
      (CommAlgCat.of ℚ (FiniteCompletion ℚ p)) D.rationalUnitaryInclusion.hom.hom)
  exact h.congr fun x => (D.unitaryLocalInclusion_apply p x).symm

variable {D} {p : Langlands.Global.FinitePlace ℚ} (c : UnramifiedChart D.toSecondKindInvolution p n)

/-- **`G(ℚ_p) = T · G₀(ℚ_p)`**: every point of the similitude group is the product of a point
of the diagonal torus of the chart and a point of the unitary group. -/
theorem exists_torus_mul_unitaryLocalInclusion (g : LocalPoints D.toSecondKindInvolution p) :
    ∃ t : c.torus, ∃ x : PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr p),
      g = (t : LocalPoints D.toSecondKindInvolution p) * D.unitaryLocalInclusion p x := by
  have hm : AlgebraInvolution.Points.multiplier D.rationalInvolution (p.adicCompletion ℚ)
      ((c.multiplierTorusPoint g : LocalPoints D.toSecondKindInvolution p)⁻¹ * g) = 1 := by
    rw [map_mul, map_inv]
    exact inv_mul_cancel _
  obtain ⟨x, hx⟩ := (D.mem_range_unitaryLocalInclusion p _).mpr hm
  exact ⟨c.multiplierTorusPoint g, x, by rw [hx, mul_inv_cancel_left]⟩

/-- The diagonal part in `G₀(ℚ_p)` of a point of the unitary Borel subgroup is its diagonal
part in the chart. -/
theorem unitaryTorusInclusion_unitaryTorusProjection (b : unitaryBorel c) :
    unitaryTorusInclusion c (unitaryTorusProjection c b) =
      c.torusProjection (unitaryBorelInclusion c b) :=
  Subtype.ext (unitaryLocalInclusion_torusPart c b)

/-- **Restriction of a principal series function to `G₀(ℚ_p)`.** A function `f` of the
principal series of `G(ℚ_p)` attached to `ξ` restricts along `D.unitaryLocalInclusion p` to a
function of the principal series of `G₀(ℚ_p)` attached to the restriction of `ξ`. -/
def restrictPrincipalSeriesFunction (ξ : c.torus →* ℂˣ)
    (f : Induction.SmoothFunctions c.borel (c.borelLine ξ)) :
    Induction.SmoothFunctions (unitaryBorel c)
      (unitaryBorelLine c (ξ.comp (unitaryTorusInclusion c))) :=
  Induction.smoothFunctionOf (unitaryBorel c) _ (fun x => f.1.1 (D.unitaryLocalInclusion p x))
    (fun b y => by
      have h := f.1.2 (unitaryBorelInclusion c b) (D.unitaryLocalInclusion p y)
      rw [unitaryBorelLine_apply, MonoidHom.comp_apply,
        unitaryTorusInclusion_unitaryTorusProjection, map_mul]
      exact h)
    (OpenSubgroup.comap (D.unitaryLocalInclusion p) (D.continuous_unitaryLocalInclusion p)
      (Classical.choose f.2))
    (fun k x => by
      have h := Classical.choose_spec f.2 ⟨D.unitaryLocalInclusion p k, k.2⟩
      rw [map_mul]
      exact congrFun (congrArg Subtype.val h) (D.unitaryLocalInclusion p x))

theorem restrictPrincipalSeriesFunction_apply (ξ : c.torus →* ℂˣ)
    (f : Induction.SmoothFunctions c.borel (c.borelLine ξ))
    (x : PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr p)) :
    (restrictPrincipalSeriesFunction c ξ f).1.1 x = f.1.1 (D.unitaryLocalInclusion p x) := rfl

/-- **Restriction to `G₀(ℚ_p)` as an intertwining map** from the restriction of the principal
series `c.principalSeries ξ` of `G(ℚ_p)` to the principal series of `G₀(ℚ_p)` attached to the
restriction of `ξ` to the diagonal torus of `G₀(ℚ_p)`. -/
def restrictPrincipalSeries (ξ : c.torus →* ℂˣ) :
    Representation.IntertwiningMap
      ((c.principalSeries ξ).representation.comp (D.unitaryLocalInclusion p))
      (unitaryPrincipalSeries c (ξ.comp (unitaryTorusInclusion c))).representation where
  toFun f := restrictPrincipalSeriesFunction c ξ f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  isIntertwining' g := by
    ext f
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change f.1.1 (D.unitaryLocalInclusion p x * D.unitaryLocalInclusion p g) =
      f.1.1 (D.unitaryLocalInclusion p (x * g))
    rw [map_mul]

/-- The restriction is injective, because `G(ℚ_p) = T · G₀(ℚ_p)` and a function of the principal
series is determined on `T · G₀(ℚ_p)` by its values on `G₀(ℚ_p)`. -/
theorem restrictPrincipalSeries_injective (ξ : c.torus →* ℂˣ) :
    Function.Injective (restrictPrincipalSeries c ξ).toLinearMap := by
  intro f₁ f₂ h
  apply Subtype.ext
  apply Subtype.ext
  funext g
  obtain ⟨t, x, rfl⟩ := exists_torus_mul_unitaryLocalInclusion c g
  have hx : f₁.1.1 (D.unitaryLocalInclusion p x) = f₂.1.1 (D.unitaryLocalInclusion p x) :=
    congrFun (congrArg (fun F => F.1.1) h) x
  have h₁ := f₁.1.2 ⟨t.1, c.torus_le_borel t.2⟩ (D.unitaryLocalInclusion p x)
  have h₂ := f₂.1.2 ⟨t.1, c.torus_le_borel t.2⟩ (D.unitaryLocalInclusion p x)
  change f₁.1.1 (t.1 * D.unitaryLocalInclusion p x) = c.borelLine ξ _ _ at h₁
  change f₂.1.1 (t.1 * D.unitaryLocalInclusion p x) = c.borelLine ξ _ _ at h₂
  change f₁.1.1 (t.1 * D.unitaryLocalInclusion p x) = f₂.1.1 (t.1 * D.unitaryLocalInclusion p x)
  rw [h₁, h₂, hx]

/-- **Reduction to the uniqueness of spherical parameters.** The matching of the spherical
constituents of the restricted similitude principal series follows from the uniqueness of the
base-change parameters of a spherical subquotient of unramified principal series of
`G₀(ℚ_p)`. -/
theorem unitaryRestrictedSphericalMatching_of_parameterUniqueness
    (hU : D.UnitarySphericalParameterUniquenessStatement) :
    D.UnitaryRestrictedSphericalMatchingStatement := by
  intro p hp c ξ ξ' Y _ _ τ hξ hξ' hfix hres hps w
  rw [← unitaryBaseChangeEigenvalues_restrict c ξ w]
  exact hU p hp c ξ' (ξ.comp (unitaryTorusInclusion c)) Y τ hξ' (fun t ht => hξ _ ht) hfix hps
    (IsSubquotientOf.of_injective (restrictPrincipalSeries c ξ)
      (restrictPrincipalSeries_injective c ξ) hres) w

end Langlands.Shimura.CentralSimpleUnitaryData
