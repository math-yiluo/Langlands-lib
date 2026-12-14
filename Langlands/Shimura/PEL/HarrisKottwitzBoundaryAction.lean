import Langlands.Shimura.PEL.HarrisKottwitzBoundaryPairing
import Langlands.Shimura.PEL.HarrisKottwitzPeriodGenerator
import Langlands.Shimura.PEL.HarrisKottwitzOrderMultiplicity

/-! # Integral period action on the reduced dual and its tangent subspace -/
noncomputable section
open scoped TensorProduct
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
attribute [local instance] invF invF'
set_option maxHeartbeats 800000
set_option quotPrecheck false

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    (M : DieudonneModule p k) {I : Type} [Fintype I] [DecidableEq I]
    (b : Module.Basis I (WittVector p k) M.X)
local notation "W" => WittVector p k
local notation "L" => FractionRing (WittVector p k)
local notation "ρ" => WittVector.constantCoeff (p := p) (R := k)
local notation "N" => Module.Dual W M.X
local notation "T" => Module.Dual k M.FrobeniusQuotient
open scoped Matrix
private local instance : RingHomSurjective (WittVector.frobeniusEquiv p k).toRingHom :=
  ⟨(WittVector.frobeniusEquiv p k).surjective⟩
local notation "q" => (LinearMap.range M.F).mkQ
local notation "S" => Module.Dual L M.RationalSpace

omit [DecidableEq I] in
theorem reducedPull_eval (a : Module.End W M.X) (x : N) :
    reducedPull M b a *ᵥ dualReduction M b x = dualReduction M b (x.comp a) := by
  funext i
  change ∑ j, (ρ) (b.repr (a (b i)) j) * (ρ) (x (b j)) = (ρ) (x (a (b i)))
  conv_rhs => rw [← b.sum_repr (a (b i))]
  simp only [map_sum, map_smul, smul_eq_mul, map_mul]

omit [DecidableEq I] in
/-- The pullback matrix acts on the subspace given by the quotient dual. -/
theorem reducedPull_tangent (a : Module.End W M.X) (x y : T)
    (hxy : ∀ z, y ((q) z) = x ((q) (a z))) :
    reducedPull M b a *ᵥ boundaryCoordinates M b x = boundaryCoordinates M b y := by
  obtain ⟨l,hl⟩ := lift_cotangent M x
  have he : boundaryCoordinates M b x = dualReduction M b l := funext fun i => (hl _).symm
  rw [he, reducedPull_eval]
  funext i
  exact (hl _).trans (hxy (b i)).symm

private theorem rational_inj (x y : M.X) (he : (1 : L) ⊗ₜ[W] x = 1 ⊗ₜ[W] y) : x = y := by
  let d := Module.Free.chooseBasis W M.X
  apply d.repr.injective
  ext i : 1
  apply IsFractionRing.injective W L
  have hc := congrArg (fun z => (d.baseChange L).repr z i) he
  simpa only [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one] using hc

section
variable {Z A : Type} [Ring Z] [Ring A] (i : Z →+* A)
  {π : M.RationalSpace →ₗ[FractionRing (WittVector p k)] M.RationalSpace}
  (P : PeriodPull A (crystalF M) π) (a : Z → Module.End (WittVector p k) M.X)
  (ha : ∀ z v, P.pull (i z) (1 ⊗ₜ[WittVector p k] v) = 1 ⊗ₜ[WittVector p k] a z v)

/-- The reduced action on dual coordinates of integral pullbacks extending to `P`. -/
def boundaryAction : Z →+* Module.End k (I → k) where
  toFun z := (reducedPull M b (a z)).mulVecLin
  map_one' := by
    have he (v) : a 1 v = v := by
      apply rational_inj M
      rw [← ha, map_one, P.one]; rfl
    apply LinearMap.ext
    intro x
    obtain ⟨l,rfl⟩ := dualReduction_surjective M b x
    change reducedPull M b (a 1) *ᵥ dualReduction M b l = dualReduction M b l
    rw [reducedPull_eval]
    exact funext fun t => congrArg (fun v => (ρ) (l v)) (he (b t))
  map_zero' := by
    have he (v) : a 0 v = 0 := by
      apply rational_inj M
      rw [← ha, map_zero, map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero]
    apply LinearMap.ext
    intro x
    obtain ⟨l,rfl⟩ := dualReduction_surjective M b x
    change reducedPull M b (a 0) *ᵥ dualReduction M b l = 0
    rw [reducedPull_eval]
    funext t
    change (ρ) (l (a 0 (b t))) = 0
    rw [he, map_zero, map_zero]
  map_mul' z w := by
    have he (v) : a (z*w) v = a w (a z v) := by
      apply rational_inj M
      rw [← ha, map_mul, P.mul, Module.End.mul_apply, ha, ha]
    apply LinearMap.ext
    intro x
    obtain ⟨l,rfl⟩ := dualReduction_surjective M b x
    change reducedPull M b (a (z*w)) *ᵥ dualReduction M b l =
      reducedPull M b (a z) *ᵥ (reducedPull M b (a w) *ᵥ dualReduction M b l)
    rw [reducedPull_eval, reducedPull_eval, reducedPull_eval]
    exact funext fun t => congrArg (fun v => (ρ) (l v)) (he (b t))
  map_add' z w := by
    have he (v) : a (z+w) v = a z v + a w v := by
      apply rational_inj M
      rw [← ha, map_add, map_add, LinearMap.add_apply, ha, ha, TensorProduct.tmul_add]
    apply LinearMap.ext
    intro x
    obtain ⟨l,rfl⟩ := dualReduction_surjective M b x
    change reducedPull M b (a (z+w)) *ᵥ dualReduction M b l =
      reducedPull M b (a z) *ᵥ dualReduction M b l + reducedPull M b (a w) *ᵥ dualReduction M b l
    rw [reducedPull_eval, reducedPull_eval, reducedPull_eval]
    funext t
    change (ρ) (l (a (z+w) (b t))) = (ρ) (l (a z (b t))) + (ρ) (l (a w (b t)))
    rw [he, map_add, map_add]

variable (h : Module.Dual (WittVector p k) M.X ≃ₗ[WittVector p k] M.X)
  (H : Module.Dual (FractionRing (WittVector p k)) M.RationalSpace →ₗ[FractionRing (WittVector p k)]
    M.RationalSpace)
  (hh : ∀ l : Module.Dual (WittVector p k) M.X,
    H (Module.Dual.baseChange (FractionRing (WittVector p k)) l) = 1 ⊗ₜ[WittVector p k] h l)

include hh ha in
omit [Fintype I] [DecidableEq I] in
theorem integral_adjoint (z w : Z)
    (hz : ∀ l : S, P.pull (i z) (H l) = H (l.comp (P.pull (i w)))) (l : N) :
    a z (h l) = h (l.comp (a w)) := by
  have hc : (Module.Dual.baseChange L l).comp (P.pull (i w)) =
      Module.Dual.baseChange L (l.comp (a w)) := by
    apply (TensorProduct.isBaseChange W _ L).algHom_ext
    intro x
    change Module.Dual.baseChange L l (P.pull (i w) (1 ⊗ₜ[W] x)) = _
    rw [ha]; rfl
  apply rational_inj M
  rw [← ha, ← hh, hz, hc, hh]

include hh in
theorem boundaryAction_adjoint (z w : Z)
    (hz : ∀ l : S, P.pull (i z) (H l) = H (l.comp (P.pull (i w)))) (x y : I → k) :
    boundaryDuality M b h (boundaryAction M b i P a ha z x) y =
      boundaryDuality M b h x (boundaryAction M b i P a ha w y) := by
  obtain ⟨u,rfl⟩ := dualReduction_surjective M b x
  obtain ⟨v,rfl⟩ := dualReduction_surjective M b y
  change boundaryDuality M b h (reducedPull M b (a z) *ᵥ dualReduction M b u) (dualReduction M b v) =
    boundaryDuality M b h (dualReduction M b u) (reducedPull M b (a w) *ᵥ dualReduction M b v)
  rw [reducedPull_eval, reducedPull_eval, boundaryDuality_apply, boundaryDuality_apply,
    LinearMap.comp_apply, integral_adjoint M i P a ha h H hh z w hz]

end
open NumberField IsDedekindDomain.HeightOneSpectrum IsLocalRing
open scoped TensorProduct Langlands.PrimeLocalIntegers KottwitzUnramified.PadicCharts
open Global.AdelicFunctoriality KottwitzLocal KottwitzUnramified KottwitzUnramified.PadicCharts
open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalDatum
variable {E K A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {L₀ : Type} [Field L₀] [NumberField L₀] [IsCMField L₀]
  [Algebra.IsQuadraticExtension ℚ L₀] {j : L₀ →+* K} {τ₀ : L₀ →+* ℂ}
  {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} (B : GeometricChart c θ)
  {Dat : HarrisKottwitzPrimeLocalDatum D C p}
  (r : ResidueField (geometricIntegers p) →+* k) (U : Dat.CompletedOrderChart)
  (hu : IsUnramifiedAt (rationalPrimePlace p) K)
  [Algebra (PrimeLocalIntegers p) k] [Infinite k]

include B r U hu in
/-- The order on the reduced Witt dual is cyclic under the tangent determinant condition
and the frame and tangent comparisons. -/
theorem boundaryGenerator
    {π : M.RationalSpace →ₗ[L] M.RationalSpace}
    (P : PeriodPull A (crystalF M) π) (a : Dat.order → Module.End W M.X)
    (ha : ∀ (z : Dat.order) v, P.pull z.val (1 ⊗ₜ[W] v) = 1 ⊗ₜ[W] a z v)
    (h : N ≃ₗ[W] M.X) (H : S →ₗ[L] M.RationalSpace)
    (hh : ∀ l : N, H (Module.Dual.baseChange L l) = 1 ⊗ₜ[W] h l)
    (hF : ∀ l : S, crystalF M (H l) = (p : L) • H (dualF (crystalF M) l))
    (had : ∀ (z : Dat.order) (l : S), P.pull z.val (H l) =
      H (l.comp (P.pull (Dat.orderInvolution z).val)))
    (hd : Fintype.card I = 2 * Module.finrank k T)
    (β : Dat.order →+* Module.End k T)
    (hβ : ∀ z x v, β z x ((q) v) = x ((q) (a z v)))
    (f : PrimeLocalRingOfIntegers K p →+* k)
    (hf : ∀ x : 𝓞 K, f (algebraMap (𝓞 K) _ x) = r (cmResidueEmbedding θ C.distinguishedEmbedding x))
    (hb : ∀ z : Fin Dat.rank → k, LinearMap.det (∑ t, z t • β (Dat.basis t)) =
      MvPolynomial.eval z (MvPolynomial.map f Dat.determinant)) :
    ∃ v : I → k, Submodule.span k (Set.range fun z => reducedPull M b (a z) *ᵥ v) = ⊤ := by
  let : Module.Finite k T := Module.Finite.of_injective _ (boundaryCoordinates_injective M b)
  let α := boundaryAction M b Dat.order.val.toRingHom P a ha
  let J := boundaryTangentPair M b h H hh hF hd
  have hi (z : Dat.order) (t : T) : α z (J.incl t) = J.incl (β z t) :=
    reducedPull_tangent M b (a z) t (β z t) (hβ z t)
  refine generator_of_tangent B r U hu β f hf hb J α hi ?_
  intro z x t
  rw [← hi]
  exact boundaryAction_adjoint M b Dat.order.val.toRingHom P a ha h H hh z
    (Dat.orderInvolution z) (had z) x (J.incl t)

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
