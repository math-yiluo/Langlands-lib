import Langlands.Shimura.Unitary.HarrisCMScalarFrameComparison
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzHeckeTraceReduction
import Langlands.Shimura.Unitary.SimilitudeAdelicGroupPoints
import Langlands.Shimura.Unitary.KottwitzPrincipalSeriesScalarAction

/-! # Local insertion in the finite adelic similitude points

An adelic point of the rational similitude group scheme which is a local point `x` at a
rational prime `p` and the identity at every other place has, as a point of `GG(𝔸_f)`,
component `x` at `p` and the identity away from `p`: it is the image of `x` under the
inclusion `x ↦ (x, 1)` of `GG(ℚ_p)` in `GG(𝔸_f) ≃ GG(ℚ_p) × GG(𝔸_f^p)`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Representation

/-- Let `π ≃ (σ₁ ∘ f₁) ⊗ (σ₂ ∘ f₂)` with `π` nonzero, and let `g` satisfy `f₁ g = x` and
`f₂ g = 1`. If `π g` acts on `Ω ⊗ V` as the scalar `a`, then `σ₁ x` acts on `Ω ⊗ U₁` as the
same scalar. -/
theorem tmul_apply_eq_smul_of_equiv_tprod {K Ω G H₁ H₂ V U₁ U₂ : Type*} [Field K] [CommRing Ω]
    [Algebra K Ω] [Monoid G] [Monoid H₁] [Monoid H₂]
    [AddCommGroup V] [Module K V] [Nontrivial V]
    [AddCommGroup U₁] [Module K U₁] [AddCommGroup U₂] [Module K U₂]
    (π : Representation K G V) (σ₁ : Representation K H₁ U₁) (σ₂ : Representation K H₂ U₂)
    (f₁ : G →* H₁) (f₂ : G →* H₂)
    (e : π.Equiv (Representation.tprod (σ₁.comp f₁) (σ₂.comp f₂)))
    {g : G} {x : H₁} (hg₁ : f₁ g = x) (hg₂ : f₂ g = 1) {a : Ω}
    (h : ∀ v, (1 : Ω) ⊗ₜ[K] π g v = a • ((1 : Ω) ⊗ₜ[K] v)) (w : U₁) :
    (1 : Ω) ⊗ₜ[K] σ₁ x w = a • ((1 : Ω) ⊗ₜ[K] w) := by
  have hU₂ : Nontrivial U₂ := by
    by_contra hU
    rw [not_nontrivial_iff_subsingleton] at hU
    obtain ⟨v₁, v₂, hv⟩ := exists_pair_ne V
    exact hv (e.toLinearEquiv.injective (Subsingleton.elim _ _))
  obtain ⟨w', hw'⟩ := exists_ne (0 : U₂)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero K hw'
  let ψ : U₁ ⊗[K] U₂ →ₗ[K] U₁ :=
    (_root_.TensorProduct.rid K U₁).toLinearMap ∘ₗ _root_.TensorProduct.map LinearMap.id ((φ w')⁻¹ • φ)
  have hψ : ∀ u, ψ (u ⊗ₜ w') = u := fun u => by
    simp [ψ, inv_mul_cancel₀ hφ]
  let v := e.toLinearEquiv.symm (w ⊗ₜ w')
  have hv : e.toLinearEquiv v = w ⊗ₜ w' := e.toLinearEquiv.apply_symm_apply _
  have hgv : e.toLinearEquiv (π g v) = σ₁ x w ⊗ₜ w' := by
    have h1 := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) v
    change e.toLinearEquiv (π g v) = _ at h1
    rw [h1, tprod_apply]
    change _root_.TensorProduct.map (σ₁ (f₁ g)) (σ₂ (f₂ g)) (e.toLinearEquiv v) = _
    rw [hv, hg₁, hg₂, map_one, _root_.TensorProduct.map_tmul, Module.End.one_apply]
  have h2 := congrArg ((ψ ∘ₗ e.toLinearEquiv.toLinearMap).baseChange Ω) (h v)
  rw [map_smul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul] at h2
  change (1 : Ω) ⊗ₜ[K] ψ (e.toLinearEquiv (π g v)) =
    a • ((1 : Ω) ⊗ₜ[K] ψ (e.toLinearEquiv v)) at h2
  rwa [hgv, hv, hψ, hψ] at h2

/-- In `(σ₁ ∘ f₁) ⊗ (σ₂ ∘ f₂) ≃ π` with `π` nonzero, the first factor is nonzero. -/
theorem nontrivial_left_of_equiv_tprod {K G H₁ H₂ V U₁ U₂ : Type*} [Field K]
    [Monoid G] [Monoid H₁] [Monoid H₂] [AddCommGroup V] [Module K V] [Nontrivial V]
    [AddCommGroup U₁] [Module K U₁] [AddCommGroup U₂] [Module K U₂]
    {π : Representation K G V} {σ₁ : Representation K H₁ U₁} {σ₂ : Representation K H₂ U₂}
    {f₁ : G →* H₁} {f₂ : G →* H₂}
    (e : π.Equiv (Representation.tprod (σ₁.comp f₁) (σ₂.comp f₂))) : Nontrivial U₁ := by
  by_contra hU
  rw [not_nontrivial_iff_subsingleton] at hU
  obtain ⟨v₁, v₂, hv⟩ := exists_pair_ne V
  exact hv (e.toLinearEquiv.injective (Subsingleton.elim _ _))

/-- Let `g` act on `K' ⊗ V` by the scalar `b` and on `Ω ⊗ V` by the scalar `a`, for field
extensions `K'` and `Ω` of `k` and a nonzero `V`. Then every `k`-embedding `ι : K' → Ω`
sends `b` to `a`. -/
theorem algHom_eq_of_tmul_apply_eq_smul {k K' Ω G V : Type*} [Field k] [Field K'] [Field Ω]
    [Algebra k K'] [Algebra k Ω] [Monoid G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (g : G) (emb : K' →ₐ[k] Ω) {b : K'} {a : Ω}
    (hb : ∀ w : V, (1 : K') ⊗ₜ[k] ρ g w = b • ((1 : K') ⊗ₜ[k] w))
    (ha : ∀ w : V, (1 : Ω) ⊗ₜ[k] ρ g w = a • ((1 : Ω) ⊗ₜ[k] w)) {w : V} (hw : w ≠ 0) :
    emb b = a := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hw
  have h1 := congrArg ((_root_.TensorProduct.rid k Ω).toLinearMap ∘ₗ
    _root_.TensorProduct.map emb.toLinearMap φ) (hb w)
  have h2 := congrArg ((_root_.TensorProduct.rid k Ω).toLinearMap ∘ₗ
    _root_.TensorProduct.map LinearMap.id φ) (ha w)
  rw [_root_.TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h1 h2
  simp only [LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearEquiv.coe_coe,
    _root_.TensorProduct.rid_tmul, AlgHom.toLinearMap_apply, map_one, LinearMap.id_apply] at h1 h2
  rw [h1, Algebra.smul_def, Algebra.smul_def] at h2
  exact mul_left_cancel₀ ((map_ne_zero _).2 hφ) h2

end Representation

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open Langlands.Shimura.KottwitzUnramified

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

omit [Module.Finite ℚ A] in
/-- The finite part of a point inserted at a finite place `q`, evaluated at `q`, is the
inserted point. -/
theorem affinePointMap_finiteEvaluation_finite_ofPlace (q : Langlands.Global.FinitePlace ℚ)
    (x : PlaceGroupPoints ℚ D.rationalGroupScheme (.inr q)) :
    D.rationalGroupScheme.affinePointMap
        (CommAlgCat.ofHom (AlgebraInvolution.finiteEvaluation q))
        (AdelicGroupPoints.finite ℚ D.rationalGroupScheme (ofPlace ℚ D.rationalGroupScheme (.inr q) x)) = x := by
  apply D.rationalGroupScheme.affinePointEvaluation_injective
  funext a
  have h := atPlace_evaluation ℚ D.rationalGroupScheme (.inr q)
    (ofPlace ℚ D.rationalGroupScheme (.inr q) x) a
  rw [atPlace_ofPlace_same] at h
  dsimp only
  rw [affinePointEvaluation_map]
  change _ = D.rationalGroupScheme.affinePointEvaluation (placeCompletion ℚ (.inr q)) x a
  rw [h]
  change AlgebraInvolution.finiteEvaluation q
    (D.rationalGroupScheme.affinePointEvaluation _
      (D.rationalGroupScheme.affinePointMap (CommAlgCat.ofHom (AlgHom.snd ℚ _ _))
        (ofPlace ℚ D.rationalGroupScheme (.inr q) x)) a) = _
  rw [affinePointEvaluation_map]
  rfl

omit [Module.Finite ℚ A] in
/-- The finite part of a point inserted at a rational prime `p₀`, restricted to the
prime-to-`p₀` finite adeles, is the identity. -/
theorem affinePointMap_primeToFiniteRestriction_finite_ofPlace (p₀ : ℕ) [Fact p₀.Prime]
    (x : PlaceGroupPoints ℚ D.rationalGroupScheme (.inr (rationalPrimePlace p₀))) :
    D.rationalGroupScheme.affinePointMap
        (CommAlgCat.ofHom (primeToFiniteRestriction p₀).toAlgHom)
        (AdelicGroupPoints.finite ℚ D.rationalGroupScheme
          (ofPlace ℚ D.rationalGroupScheme (.inr (rationalPrimePlace p₀)) x)) = 1 := by
  apply D.rationalGroupScheme.affinePointEvaluation_injective
  funext a
  dsimp only
  rw [affinePointEvaluation_map]
  apply RestrictedProduct.ext
  intro v
  have hv : v.1 ≠ rationalPrimePlace p₀ := fun h => v.2 (h ▸ natCast_mem_rationalPrimePlace p₀)
  let ev : PrimeToFiniteAdeles p₀ →ₐ[ℚ] FiniteCompletion ℚ v.1 :=
    { toRingHom := RestrictedProduct.evalRingHom
        (fun v : PrimeToFinitePlace p₀ => FiniteCompletion ℚ v.1) v
      commutes' := fun _ => rfl }
  have h1 := affinePointEvaluation_map D.rationalGroupScheme (CommAlgCat.ofHom ev)
    (1 : D.rationalGroupScheme.affinePoints (CommAlgCat.of ℚ (PrimeToFiniteAdeles p₀))) a
  rw [map_one] at h1
  refine Eq.trans ?_ h1
  have h := atPlace_evaluation ℚ D.rationalGroupScheme (.inr v.1)
    (ofPlace ℚ D.rationalGroupScheme (.inr (rationalPrimePlace p₀)) x) a
  rw [atPlace_ofPlace_of_ne ℚ D.rationalGroupScheme _ _ (fun h => hv (Sum.inr.inj h))] at h
  change _ = D.rationalGroupScheme.affinePointEvaluation (placeCompletion ℚ (.inr v.1)) 1 a
  rw [h]
  change (D.rationalGroupScheme.affinePointEvaluation _
      (D.rationalGroupScheme.affinePointMap (CommAlgCat.ofHom (AlgHom.snd ℚ _ _))
        (ofPlace ℚ D.rationalGroupScheme (.inr (rationalPrimePlace p₀)) x)) a) v.1 = _
  rw [affinePointEvaluation_map]
  rfl

/-- **Local insertion.** A point `x` of the similitude group scheme over `ℚ_{p₀}`, inserted
at `p₀` in the adelic points, has finite adelic component the image of `x` under the
inclusion `x ↦ (x, 1)` of `GG(ℚ_{p₀})` in `GG(𝔸_f) ≃ GG(ℚ_{p₀}) × GG(𝔸_f^{p₀})`. -/
theorem adelicPointsContinuousEquiv_ofPlace_snd (p₀ : ℕ) [Fact p₀.Prime]
    (x : PlaceGroupPoints ℚ D.rationalGroupScheme (.inr (rationalPrimePlace p₀))) :
    (D.adelicPointsContinuousEquiv
        (ofPlace ℚ D.rationalGroupScheme (.inr (rationalPrimePlace p₀)) x)).2 =
      localInclusion p₀ D.rationalInvolution
        (D.similitudePlacePointsEquiv (rationalPrimePlace p₀) x) := by
  let τ := D.rationalInvolution
  let b := AdelicGroupPoints.finite ℚ D.rationalGroupScheme
    (ofPlace ℚ D.rationalGroupScheme (.inr (rationalPrimePlace p₀)) x)
  change D.finiteAdelicPointsEquiv b = _
  apply (localSplit p₀ τ).injective
  rw [localInclusion_apply, ContinuousMulEquiv.apply_symm_apply]
  refine Prod.ext ?_ ?_
  · rw [localSplit_apply_fst]
    change τ.pointsMap (AlgebraInvolution.finiteEvaluation (rationalPrimePlace p₀))
      (D.finiteAdelicPointsEquiv b) = _
    rw [← finiteAdelicPointsEquiv_evaluation]
    exact congrArg (D.rationalAffinePointsEquiv _)
      (affinePointMap_finiteEvaluation_finite_ofPlace D (rationalPrimePlace p₀) x)
  · change (τ.finiteAdelicPointsSplit p₀ (Fact.out : p₀.Prime).ne_zero
      (D.finiteAdelicPointsEquiv b)).2 = 1
    rw [AlgebraInvolution.finiteAdelicPointsSplit_apply_snd]
    have h := D.rationalAffinePointsEquiv_naturality
      (CommAlgCat.ofHom (primeToFiniteRestriction p₀).toAlgHom) b
    have h1 := affinePointMap_primeToFiniteRestriction_finite_ofPlace D p₀ x
    rw [affinePointMap_apply] at h1
    rw [h1, map_one] at h
    exact h.symm

omit [IsScalarTower ℚ K A] in
/-- **The local component of a central scalar.** Let `πf ≃ πp ⊗ π^p` along
`GG(𝔸_f) ≃ GG(ℚ_p) × GG(𝔸_f^p)` with `πf` nonzero. If `x ∈ GG(ℚ_p)`, inserted at `p`, acts
by the scalar `a` on `Ω ⊗ πf`, then `x` acts by `a` on `Ω ⊗ πp`. -/
theorem tmul_local_apply_eq_smul_of_localInclusion {k Ω : Type} [Field k] [CommRing Ω]
    [Algebra k Ω] {V : Type} [AddCommGroup V] [Module k V] [Nontrivial V]
    (πf : Representation k D.rationalInvolution.FiniteAdelicPoints V) (p : ℕ) [Fact p.Prime]
    (πp : SmoothRep.{0, 0, 0} k (LocalPoints D.toSecondKindInvolution (rationalPrimePlace p)))
    (πaway : Rep.{0} k (D.rationalInvolution.PrimeToPoints p))
    (e : πf.Equiv (Representation.tprod
      (πp.representation.comp
        (D.rationalInvolution.finiteLocalMap (rationalPrimePlace p)).toMonoidHom)
      (πaway.ρ.comp ((MonoidHom.snd _ _).comp
        (D.rationalInvolution.finiteAdelicPointsSplit p
          (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom))))
    (x : LocalPoints D.toSecondKindInvolution (rationalPrimePlace p)) {a : Ω}
    (h : ∀ v, (1 : Ω) ⊗ₜ[k] πf (localInclusion p D.rationalInvolution x) v =
      a • ((1 : Ω) ⊗ₜ[k] v)) (w : πp) :
    (1 : Ω) ⊗ₜ[k] πp.representation x w = a • ((1 : Ω) ⊗ₜ[k] w) := by
  refine Representation.tmul_apply_eq_smul_of_equiv_tprod πf _ _ _ _ e ?_ ?_ h w
  · change D.rationalInvolution.finiteLocalMap (rationalPrimePlace p)
      (localInclusion p D.rationalInvolution x) = x
    rw [← localSplit_apply_fst, localInclusion_apply, ContinuousMulEquiv.apply_symm_apply]
  · change (localSplit p D.rationalInvolution (localInclusion p D.rationalInvolution x)).2 = 1
    rw [localInclusion_apply, ContinuousMulEquiv.apply_symm_apply]

end Langlands.Shimura.CentralSimpleUnitaryData

namespace Langlands.Shimura.KottwitzDual

open Langlands.Global Langlands.Global.AdelicFunctoriality KottwitzUnramified

variable {L : Type} [Field L] [NumberField L] {p : ℕ} [Fact p.Prime]

set_option quotPrecheck false

local notation "𝔭" => rationalPrimePlace p

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A]
  [IsCMField L] [Algebra.IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  (C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E (algebraMap L F) τ₀))
  (θ : ℂ →+* PadicAlgCl p)

local notation "Φ" => harrisCMSection E (algebraMap L F) τ₀
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀
local notation "σ" => D.toSecondKindInvolution

/-- **The central principal-series parameter.** Let `πf ≃ πp ⊗ π^p` be a nonzero
representation of `GG(𝔸_f)` over `k` whose central action through the imaginary quadratic
scalars is given by a Hecke character `ω` of `L` on `ℂ ⊗ πf` (for an algebra structure
`k → ℂ`). Then for every principal-series parameter `ξ` of `πp` over `k̄` and every
`k`-embedding `ι : k̄ → ℂ`, `ι(ξ(m(p)))` at the common central cocharacter point `m(p)` is
the value of `ω` at the inverse local norm of the prime unit from the distinguished CM
place `w` to the place `u` of `L` below it. -/
theorem algHom_principalSeriesParameter_cocharPoint_eq (c : UnramifiedChart σ 𝔭 n)
    (hunr : IsUnramifiedAt 𝔭 F) (hrank : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished) (hn : 0 < n)
    (m : localCocharacters E F 𝔭 n)
    (hm : embeddingCochar θ Φ m =
      normCochar n (frobeniusCMPerm hΦ θ) (localDegree p θ C.hodgeFunction)
        (harrisCMCentralWeight (E →+* ℝ) n))
    {k : Type} [Field k] [Algebra k ℂ] {V : Type} [AddCommGroup V] [Module k V] [Nontrivial V]
    (πf : Representation k D.rationalInvolution.FiniteAdelicPoints V)
    (πp : SmoothRep.{0, 0, 0} k (LocalPoints σ 𝔭))
    (πaway : Rep.{0} k (D.rationalInvolution.PrimeToPoints p))
    (e : πf.Equiv (Representation.tprod
      (πp.representation.comp (D.rationalInvolution.finiteLocalMap 𝔭).toMonoidHom)
      (πaway.ρ.comp ((MonoidHom.snd _ _).comp
        (D.rationalInvolution.finiteAdelicPointsSplit p
          (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom))))
    (ω : HeckeCharacter L)
    (hω : ∀ (u : Langlands.Global.FinitePlace L) (y : (FiniteCompletion L u)ˣ) (v : V),
      (1 : ℂ) ⊗ₜ[k] πf (D.adelicPointsContinuousEquiv
          (D.clozelCMScalarIdeles L (finiteIdeleInclusion L u y))).2 v =
        ((ω.finiteComponent u y : ℂˣ) : ℂ) • ((1 : ℂ) ⊗ₜ[k] v))
    (emb : AlgebraicClosure k →ₐ[k] ℂ) (ξ : c.torus →* (AlgebraicClosure k)ˣ)
    (hξ : c.HasPrincipalSeriesParameter πp ξ) :
    let φ₀ := Φ C.distinguished
    let w := harrisPlace p θ φ₀
    let u := harrisPlace p θ (φ₀.comp (algebraMap L F))
    letI : w.1.asIdeal.LiesOver u.1.asIdeal := (harrisPlaceOverRestriction (L := L) θ φ₀).2
    emb ((ξ (c.cocharPoint m) : (AlgebraicClosure k)ˣ) : AlgebraicClosure k) =
      ((ω.finiteComponent u.1
        (FiniteExtension.localUnitNorm u.1 w.1 (primeUnit 𝔭 w))⁻¹ : ℂˣ) : ℂ) := by
  dsimp only
  have hcomm : ∀ g : LocalPoints σ 𝔭, Commute (c.cocharPoint m : LocalPoints σ 𝔭) g :=
    norm_harrisCMCentralWeight_cocharPoint_commute (θ := θ) (c := c) hn _ m hm
  have hb : ∀ x : πp, (1 : AlgebraicClosure k) ⊗ₜ[k]
      πp.representation (c.cocharPoint m : LocalPoints σ 𝔭) x =
      ((ξ (c.cocharPoint m) : (AlgebraicClosure k)ˣ) : AlgebraicClosure k) •
        ((1 : AlgebraicClosure k) ⊗ₜ[k] x) := fun x =>
    (scalarExtension_tmul _ πp.representation _ 1 x).symm.trans
      (UnramifiedChart.HasPrincipalSeriesParameter.apply_central (c := c) (ξ := ξ) hξ _
        hcomm _)
  have hins := D.adelicPointsContinuousEquiv_ofPlace_snd p
    ((D.similitudePlacePointsEquiv 𝔭).symm (c.cocharPoint m : LocalPoints σ 𝔭))
  rw [ofPlace_cocharPoint_eq_clozelCMScalarIdeles D C θ c hunr hrank m hm,
    MulEquiv.apply_symm_apply] at hins
  have ha := CentralSimpleUnitaryData.tmul_local_apply_eq_smul_of_localInclusion D πf p πp πaway e
    (c.cocharPoint m : LocalPoints σ 𝔭) (fun v => by rw [← hins]; exact hω _ _ v)
  have := Representation.nontrivial_left_of_equiv_tprod e
  obtain ⟨x, hx⟩ := exists_ne (0 : πp)
  exact Representation.algHom_eq_of_tmul_apply_eq_smul πp.representation _ emb hb ha hx

end Langlands.Shimura.KottwitzDual
