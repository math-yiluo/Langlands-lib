import Langlands.Covering.KazhdanPatterson.KPScalarValueBounds

/-! # Genuine principal series vectors and intertwiners from scalar value functions -/

noncomputable section

open scoped NNReal ENNReal
open MeasureTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open ClosedSemidirect (trivialRadicalCharacter)

attribute [local instance] trivialCoefficientAction

universe u

/-! ### Normalized induction from a character of a subgroup of the Levi -/

section Generic

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  (T : ClosedSemidirect.Triple G) (Ω : Subgroup T.M) (ω : Ω →* ℂˣ)

/-- Scalar values are covariant under left translation by `Ω`:
`f(a y)(1) = δ^{1/2}(a) ω(a) f(y)(1)`. -/
theorem inducedScalar_mul :
    let τ := (Induction.smoothInductionFunctor Ω).obj (Rep.of (characterRepresentation ω))
    let χ := trivialRadicalCharacter T
    ∀ (f : χ.normalizedInductionFunctor.obj τ) (a : Ω) (y : G),
      (f.val.val (((a : T.M) : G) * y)).val.val 1 =
        (T.halfModulus a : ℂ) * (ω a : ℂ) * (f.val.val y).val.val 1 := by
  intro τ χ f a y
  have h1 := inducedTorusValue_mul T Ω ω f 1 1 a y
  have h2 := inducedTorusValue_covariant T Ω ω (f.val.val y) a 1
  simp only [OneMemClass.coe_one, one_mul] at h1
  rw [mul_one] at h2
  rw [h1, h2, mul_assoc]

/-- A function on `G` that is left invariant under `U`, covariant under `Ω` like a scalar value
and right invariant under an open subgroup is the scalar value function of a vector of the
normalized induction of `Ind_Ω^M ω`, provided the kernel of the half modulus is open. The
vector at `x` is the torus function `l ↦ δ^{-1/2}(l) S(l x)`. -/
theorem exists_inducedScalar_eq (hδ : IsOpen (T.halfModulus.ker : Set T.M)) (S : G → ℂ)
    (hU : ∀ (u : T.U) (y : G), S ((u : G) * y) = S y)
    (hΩ : ∀ (a : Ω) (y : G),
      S (((a : T.M) : G) * y) = (T.halfModulus a : ℂ) * (ω a : ℂ) * S y)
    (K : OpenSubgroup G) (hK : ∀ (k : K) (y : G), S (y * k) = S y) :
    let τ := (Induction.smoothInductionFunctor Ω).obj (Rep.of (characterRepresentation ω))
    let χ := trivialRadicalCharacter T
    ∃ f : χ.normalizedInductionFunctor.obj τ, ∀ x, (f.val.val x).val.val 1 = S x := by
  intro τ χ
  let φ : G → T.M → ℂ := fun x l => (T.halfModulus l : ℂ)⁻¹ * S ((l : G) * x)
  have hφcov : ∀ (x : G) (a : Ω) (l : T.M),
      φ x ((a : T.M) * l) = characterRepresentation ω a (φ x l) := by
    intro x a l
    show (T.halfModulus ((a : T.M) * l) : ℂ)⁻¹ * S ((((a : T.M) * l : T.M) : G) * x) =
      (ω a : ℂ) * ((T.halfModulus l : ℂ)⁻¹ * S ((l : G) * x))
    have ha : (T.halfModulus (a : T.M) : ℂ) ≠ 0 := Units.ne_zero _
    have hl : (T.halfModulus l : ℂ) ≠ 0 := Units.ne_zero _
    rw [map_mul, Units.val_mul, Subgroup.coe_mul, mul_assoc, hΩ]
    field_simp
  let Kx : G → OpenSubgroup T.M := fun x =>
    ⟨T.halfModulus.ker, hδ⟩ ⊓
      K.comap ((MulAut.conj x⁻¹).toMonoidHom.comp T.M.subtype)
        ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  have hφK : ∀ (x : G) (k : Kx x) (l : T.M), φ x (l * k) = φ x l := by
    intro x k l
    obtain ⟨hk1, hk2⟩ := k.property
    have hk1' : T.halfModulus (k : T.M) = 1 := hk1
    have hk2' : x⁻¹ * ((k : T.M) : G) * x⁻¹⁻¹ ∈ K := hk2
    rw [inv_inv] at hk2'
    show (T.halfModulus (l * (k : T.M)) : ℂ)⁻¹ * S (((l * (k : T.M) : T.M) : G) * x) =
      (T.halfModulus l : ℂ)⁻¹ * S ((l : G) * x)
    rw [map_mul, hk1', mul_one, Subgroup.coe_mul]
    congr 1
    have h := hK ⟨_, hk2'⟩ ((l : G) * x)
    rw [← h]
    congr 1
    group
  let Φ : G → τ := fun x =>
    Induction.smoothFunctionOf Ω (characterRepresentation ω) (φ x) (hφcov x) (Kx x) (hφK x)
  have hΦ : ∀ (x : G) (l : T.M), (Φ x).val.val l = φ x l := fun _ _ => rfl
  have hcov : ∀ (u : T.U) (m : T.M) (y : G),
      Φ ((u : G) * m * y) =
        ((χ.theta u : ℂ) * (T.halfModulus m : ℂ)) • τ.representation m (Φ y) := by
    intro u m y
    apply Subtype.ext
    apply Subtype.ext
    funext l
    show φ ((u : G) * m * y) l = ((χ.theta u : ℂ) * (T.halfModulus m : ℂ)) * φ y (l * m)
    have hθ : (χ.theta u : ℂ) = 1 := rfl
    have hlu : (l : G) * u * (l : G)⁻¹ ∈ T.U :=
      (Subgroup.mem_normalizer_iff.mp (T.normalizes l.property) u).mp u.property
    have hS : S ((l : G) * ((u : G) * m * y)) = S ((l : G) * m * y) := by
      have h := hU ⟨_, hlu⟩ ((l : G) * m * y)
      rw [← h]
      congr 1
      group
    have hm : (T.halfModulus m : ℂ) ≠ 0 := Units.ne_zero _
    have hl : (T.halfModulus l : ℂ) ≠ 0 := Units.ne_zero _
    show (T.halfModulus l : ℂ)⁻¹ * S ((l : G) * ((u : G) * m * y)) =
      ((χ.theta u : ℂ) * (T.halfModulus m : ℂ)) *
        ((T.halfModulus (l * m) : ℂ)⁻¹ * S (((l * m : T.M) : G) * y))
    rw [hθ, hS, map_mul, Units.val_mul, Subgroup.coe_mul]
    field_simp
  have hKΦ : ∀ (k : K) (y : G), Φ (y * k) = Φ y := by
    intro k y
    apply Subtype.ext
    apply Subtype.ext
    funext l
    show (T.halfModulus l : ℂ)⁻¹ * S ((l : G) * (y * k)) = (T.halfModulus l : ℂ)⁻¹ * S ((l : G) * y)
    rw [← mul_assoc, hK k]
  refine ⟨χ.normalizedFunctionOf τ Φ hcov K hKΦ, fun x => ?_⟩
  show (T.halfModulus (1 : T.M) : ℂ)⁻¹ * S (((1 : T.M) : G) * x) = S x
  rw [map_one, Units.val_one, inv_one, one_mul, OneMemClass.coe_one, one_mul]

end Generic

/-! ### Genuine principal series -/

section Cover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)

theorem scalarValue_add (f f' : letI := D.topology; (P.principalSeries hn).obj) :
    P.scalarValue hn (f + f') = P.scalarValue hn f + P.scalarValue hn f' :=
  rfl

theorem scalarValue_smul (c : ℂ) (f : letI := D.topology; (P.principalSeries hn).obj) :
    P.scalarValue hn (c • f) = c • P.scalarValue hn f :=
  rfl

/-- Scalar values are covariant under the inducing subgroup:
`S_f(a y) = δ^{1/2}(a) ω(a) S_f(y)`. -/
theorem scalarValue_mul (f : letI := D.topology; (P.principalSeries hn).obj) (a : P.subgroup)
    (y : σ.Extension) :
    P.scalarValue hn f (((a : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) * y) =
      (((kpTorusHalfModulus σ D hn a : ℝ≥0) : ℝ) : ℂ) * (P.character a : ℂ) *
        P.scalarValue hn f y := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear (m + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  rw [kpTorusHalfModulus_val]
  exact inducedScalar_mul (kpParabolicTriple σ D hn (BlockShape.singletons (m + 1)))
    P.subgroup P.character f a y

/-- A function on the cover that is left invariant under the lifted upper unipotent group,
covariant under the inducing subgroup like a scalar value and right invariant under an open
subgroup is the scalar value function of a vector of the genuine principal series. -/
theorem exists_scalarValue_eq (S : σ.Extension → ℂ)
    (hU : ∀ u ∈ kpWhittakerSubgroup σ D hn, ∀ y, S (u * y) = S y)
    (hΩ : ∀ (a : P.subgroup) (y : σ.Extension),
      S (((a : leviPreimage (BlockShape.singletons (m + 1)) σ) : σ.Extension) * y) =
        (((kpTorusHalfModulus σ D hn a : ℝ≥0) : ℝ) : ℂ) * (P.character a : ℂ) * S y)
    (K : letI := D.topology; OpenSubgroup σ.Extension)
    (hK : ∀ (k : K) (y : σ.Extension), S (y * k) = S y) :
    ∃ f : (letI := D.topology; (P.principalSeries hn).obj), P.scalarValue hn f = S := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear (m + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear (m + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (m + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  have h := exists_inducedScalar_eq (kpParabolicTriple σ D hn (BlockShape.singletons (m + 1)))
    P.subgroup P.character (kpParabolicTriple σ D hn _).isOpen_ker_halfModulus S
    (fun u y => hU u.val u.property y)
    (fun a y => by rw [hΩ a y, kpTorusHalfModulus_val]; rfl) K hK
  dsimp only at h
  obtain ⟨f, hf⟩ := h
  exact ⟨f, funext hf⟩

/-- A family of scalar value functions that is additive, homogeneous and compatible with right
translation, and that consists of scalar value functions of the target, comes from an
intertwiner. -/
theorem exists_intertwiner_of_scalar (Q : KPPrincipalSeriesCharacter σ D ε)
    (A : (letI := D.topology; (P.principalSeries hn).obj) → σ.Extension → ℂ)
    (hex : ∀ f, ∃ f' : (letI := D.topology; (Q.principalSeries hn).obj),
      Q.scalarValue hn f' = A f)
    (hadd : ∀ f f', A (f + f') = A f + A f')
    (hsmul : ∀ (c : ℂ) f, A (c • f) = c • A f)
    (hact : ∀ (y : σ.Extension) f (x : σ.Extension),
      A (letI := D.topology; (P.principalSeries hn).obj.representation y f) x = A f (x * y)) :
    ∃ I : KPPrincipalSeriesIntertwiner hn P Q, ∀ f x, Q.scalarValue hn (I f) x = A f x := by
  let : TopologicalSpace σ.Extension := D.topology
  let J : (P.principalSeries hn).obj → (Q.principalSeries hn).obj := fun f => (hex f).choose
  have hJ : ∀ f, Q.scalarValue hn (J f) = A f := fun f => (hex f).choose_spec
  let L : (P.principalSeries hn).obj →ₗ[ℂ] (Q.principalSeries hn).obj :=
    { toFun := J
      map_add' := fun f f' => Q.scalarValue_injective hn (by
        rw [scalarValue_add, hJ, hJ, hJ, hadd])
      map_smul' := fun c f => Q.scalarValue_injective hn (by
        rw [RingHom.id_apply, scalarValue_smul, hJ, hJ, hsmul]) }
  refine ⟨{ toLinearMap := L, isIntertwining' := fun y => LinearMap.ext fun f => ?_ },
    fun f x => congrFun (hJ f) x⟩
  apply Q.scalarValue_injective hn
  funext x
  change Q.scalarValue hn (J ((P.principalSeries hn).obj.representation y f)) x =
    Q.scalarValue hn (J f) (x * y)
  rw [hJ, hJ, hact]

/-- Rescaling the measure of an absolutely convergent standard integral rescales an intertwiner
realizing it. -/
theorem exists_hasKPIntertwiningIntegral_smul {w : Equiv.Perm (Fin (m + 1))} {g : σ.Extension}
    {hg : projection σ g = permutation (m + 1) F w}
    {μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)}
    {I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg)}
    (H : HasKPIntertwiningIntegral hn P hg μ I) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    ∃ I' : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg),
      HasKPIntertwiningIntegral hn P hg (c • μ) I' := by
  let : TopologicalSpace σ.Extension := D.topology
  let Q := P.weylTwist hg
  obtain ⟨I', hI'⟩ := P.exists_intertwiner_of_scalar hn Q
    (fun f x => (c.toReal : ℂ) * Q.scalarValue hn (I f) x)
    (fun f => ⟨(c.toReal : ℂ) • I f, rfl⟩)
    (fun f f' => by
      funext x
      rw [map_add, scalarValue_add, Pi.add_apply, Pi.add_apply, mul_add])
    (fun a f => by
      funext x
      rw [map_smul, scalarValue_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        mul_left_comm])
    (fun y f x => by
      change (c.toReal : ℂ) * Q.scalarValue hn
          (I.toLinearMap ((P.principalSeries hn).obj.representation y f)) x = _
      rw [← LinearMap.comp_apply, I.isIntertwining' y, LinearMap.comp_apply]
      rfl)
  refine ⟨I', fun f x => ⟨(H f x).1.smul_measure hc, ?_⟩⟩
  rw [hI', (H f x).2, integral_smul_measure, Complex.real_smul]

end KPPrincipalSeriesCharacter

end Cover

end Langlands.KazhdanPatterson
