import Langlands.Stabilization.Geometric.LocalCentralCancellation

/-! # Local representatives of the epsilon values on the Levi subgroup -/

noncomputable section
open Filter
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.TraceFormula.Ordinary

set_option autoImplicit false

universe u v w s t l k z q r

namespace Langlands.Stabilization.Geometric

section Extension

variable {A : Tests.{u,v}} {F : Filter A.Index} {g₀ : Dist A →ₗ[ℂ] Dist A}

/-- Extension to all singular arguments (Arthur, *A stable trace formula III*, p. 33): if the
coefficients of the given Levi subgroup in the ordinary germ data are the values on the rational
basis of two linear forms `IE` and `I` on the local dual, the singular difference is `IE - I`. -/
theorem OrdinaryGermData.singular_eq_sub {hg : IsGerm A F g₀} {φ : A.Index → ℂ}
    (d : OrdinaryGermData.{u,v,l,k} hg φ) (IE I : geometricAt A F →ₗ[ℂ] ℂ)
    (hE : ∀ r : d.rational, d.coeffE d.m r = IE (d.basis r))
    (hI : ∀ r : d.rational, d.coeff d.m r = I (d.basis r)) :
    d.singular = IE - I :=
  d.basis.ext fun r => by
    rw [d.singular_basis, LinearMap.sub_apply, hE, hI]

/-- Extension to all singular arguments in the stable case: if the coefficients of the datum of
the given Levi subgroup are the values on the basis of a linear form `SG` on the stable local
dual, the singular stable difference is `SG`. -/
theorem StableGermData.singular_eq {hg : IsGerm A F g₀} {φ : A.Index → ℂ}
    (d : StableGermData.{u,v,l,k,z} hg φ) (SG : geometricAt A F →ₗ[ℂ] ℂ)
    (h : ∀ r, d.coeff d.m d.e₀ r = SG (d.basis r)) :
    d.singular = SG :=
  d.basis.ext fun r => by
    rw [d.singular_basis, h]

end Extension

/-- The descent sum of Arthur, *A stable trace formula III*, p. 34 and p. 38, vanishes when the
coefficient of the top Levi subgroup vanishes and the terms of the other Levi subgroups vanish. -/
theorem descent_sum_eq_zero {𝓛 : Type l} [Fintype 𝓛] (top : 𝓛) (d e : 𝓛 → ℂ)
    (coeff : d top = 0) (vanish : ∀ L, L ≠ top → e L = 0) :
    ∑ L, d L * e L = 0 := by
  refine Finset.sum_eq_zero fun L _ => ?_
  by_cases hL : L = top
  · rw [hL, coeff, zero_mul]
  · rw [vanish L hL, mul_zero]

section Lifts

variable {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
  [LocallyCompactSpace M] [TotallyDisconnectedSpace M] {B : Type v} [AddCommGroup B]
  {D : HeightChart M B} {ι : Type w} {Y : Type s} [TopologicalSpace Y]

/-- A test space `Hm` of the Levi subgroup at the place, with orbital values `orbital` at the
arguments `Γ`, realized in the equivariant almost compact orbital classes `I_ac(M_v, ζ_v)`
(Arthur, *A stable trace formula III*, p. 28): `cl` takes a test to its class and is onto, every
argument `γ` lies over the semisimple class `pt γ` and is the element `dual γ` of the local dual
there, and the orbital value of a test at `γ` is the value of `dual γ` on the central component of
its class at `pt γ`. -/
structure LeviRealization (O : OrbitalChart D ι) (Z : Subgroup M) (ζ : Z →* Circle) (S : Set ι)
    (p : S → Y) (hY : Y → B) {Hm : Type q} [AddCommGroup Hm] [Module ℂ Hm] {Γ : Type z}
    (orbital : Hm →ₗ[ℂ] (Γ → ℂ)) where
  /-- The class of a test. -/
  cl : Hm →ₗ[ℂ] (centralTests O Z ζ).Q
  cl_surjective : Function.Surjective cl
  /-- The semisimple class of an argument. -/
  pt : Γ → Y
  /-- An argument as an element of the local dual at its semisimple class. -/
  dual : ∀ γ, geometricAt (centralCompactTests O Z ζ S) (classFilter p (pt γ))
  orbital_eq : ∀ y γ, orbital y γ = (dual γ).1 (centralComponent O S (hY (pt γ)) (cl y))

/-- The orbital values at the arguments `dual` of the uniformly smooth, `ζ⁻¹`-equivariant almost
compact functions `H_ac(M_v, ζ_v)` themselves. -/
def acOrbital (O : OrbitalChart D ι) (Z : Subgroup M) (ζ : Z →* Circle) (S : Set ι)
    (p : S → Y) (hY : Y → B) {Γ : Type z} (pt : Γ → Y)
    (dual : ∀ γ, geometricAt (centralCompactTests O Z ζ S) (classFilter p (pt γ))) :
    centralAc D Z ζ →ₗ[ℂ] (Γ → ℂ) :=
  LinearMap.pi fun γ => (dual γ).1.comp
    ((centralComponent O S (hY (pt γ))).comp (centralTests O Z ζ).kernel.mkQ)

/-- `H_ac(M_v, ζ_v)` with its orbital values realizes the equivariant almost compact orbital
classes. -/
def acRealization (O : OrbitalChart D ι) (Z : Subgroup M) (ζ : Z →* Circle) (S : Set ι)
    (p : S → Y) (hY : Y → B) {Γ : Type z} (pt : Γ → Y)
    (dual : ∀ γ, geometricAt (centralCompactTests O Z ζ S) (classFilter p (pt γ))) :
    LeviRealization O Z ζ S p hY (Hm := centralAc D Z ζ) (Γ := Γ)
      (acOrbital O Z ζ S p hY pt dual) where
  cl := (centralTests O Z ζ).kernel.mkQ
  cl_surjective := Submodule.mkQ_surjective _
  pt := pt
  dual := dual
  orbital_eq _ _ := rfl

variable {O : OrbitalChart D ι} {Z : Subgroup M} {ζ : Z →* Circle} {S : Set ι} {p : S → Y}
  {hY : Y → B} {Hm : Type q} [AddCommGroup Hm] [Module ℂ Hm] {Γ : Type z}
  {orbital : Hm →ₗ[ℂ] (Γ → ℂ)}

/-- A local representative on the Levi subgroup. If the central components of the class `ε f`
take on the local duals the values `δ c f`, and `a f γ` is the value of `δ (pt γ) f` at the
argument `γ`, a test `y` of the Levi subgroup has orbital values `a f`. If moreover `a f`
vanishes on the induced arguments and the tests whose orbital values vanish there are cuspidal,
`y` is cuspidal. -/
theorem LeviRealization.exists_lift (R : LeviRealization O Z ζ S p hY orbital)
    {H : Type t} (ε : H → (centralTests O Z ζ).Q)
    (δ : ∀ c, H → geometricAt (centralCompactTests O Z ζ S) (classFilter p c) →ₗ[ℂ] ℂ)
    (hsing : ∀ f c (τ : geometricAt (centralCompactTests O Z ζ S) (classFilter p c)),
      τ.1 (centralComponent O S (hY c) (ε f)) = δ c f τ)
    (a : H → Γ → ℂ) (ha : ∀ f γ, a f γ = δ (R.pt γ) f (R.dual γ))
    (cusp : Submodule ℂ Hm) (induced : Set Γ)
    (hcusp : ∀ y, (∀ γ ∈ induced, orbital y γ = 0) → y ∈ cusp)
    (Cf : H → Prop) (hvan : ∀ f, Cf f → ∀ γ ∈ induced, a f γ = 0) (f : H) :
    ∃ y, orbital y = a f ∧ (Cf f → y ∈ cusp) := by
  obtain ⟨y, hy⟩ := R.cl_surjective (ε f)
  have horb : orbital y = a f := funext fun γ => by
    rw [R.orbital_eq, hy, hsing, ha]
  refine ⟨y, horb, fun hf => hcusp y fun γ hγ => ?_⟩
  rw [horb]
  exact hvan f hf γ hγ

/-- Arthur, *A stable trace formula III*, Proposition 3.1(a) at a place, in the form of a local
representative on the Levi subgroup. The germ data and their hypotheses are those of
`centralEpsilon_of_ordinaryGerms`. Suppose that at each argument `γ` the weighted orbital
integrals `I^E_M(γ, f)` and `I_M(γ, f)` are the values at `dual γ` of linear forms `IE f (pt γ)`
and `I f (pt γ)` on the local dual whose values on the rational basis are the coefficients of the
given Levi subgroup in the germ data, and that `a f γ` is their difference (3.1). Suppose that at
the induced arguments the descent formula holds, with vanishing coefficient `d` of the top Levi
subgroup and with the induction hypothesis `Iε = I` for the other Levi subgroups. Then every
test `f` has a cuspidal representative: a test `y` of the Levi subgroup with orbital values
`a f`, cuspidal whenever `Cf f`. -/
theorem weighted_of_ordinaryGerms
    (hC : Ordinary.Local.OrdinaryGermCancellationStatement.{w,l,k})
    [SMul Z ι] [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    (hZ : IsCentralTranslation O Z ζ) (hS : ∀ i, ∃ (z : Z) (j : ι), j ∈ S ∧ z • j = i)
    (P : OrbitalSpace (centralCompactTests O Z ζ S) p)
    (hloc : IsLocallyConstant hY) (hht : ∀ j : S, O.ht j = hY (p j))
    (hfin : ∀ c, FiniteDimensional ℂ (LocalTests (centralCompactTests O Z ζ S) (classFilter p c)))
    (g : Y → Dist (centralCompactTests O Z ζ S) →ₗ[ℂ] Dist (centralCompactTests O Z ζ S))
    (hg : ∀ c, IsGerm (centralCompactTests O Z ζ S) (classFilter p c) (g c))
    {H : Type t} [AddCommGroup H] [Module ℂ H] (Φ : H →ₗ[ℂ] (ι → ℂ))
    (hΦ : ∀ f (z : Z) i, Φ f (z • i) = (ζ z : ℂ)⁻¹ * Φ f i)
    (κ : H →ₗ[ℂ] (centralTests O Z ζ).Q)
    (data : ∀ f c, OrdinaryGermData.{u,w,l,k} (hg c) fun j : S => Φ f j.val)
    (bounded : ∀ f, ∃ K : Set Y, IsCompact K ∧
      ∀ j : S, Φ f j.val + (centralTests O Z ζ).eval j.val (κ f) ≠ 0 → p j ∈ K)
    (R : LeviRealization O Z ζ S p hY orbital)
    (IE I : ∀ (_ : H) c, geometricAt (centralCompactTests O Z ζ S) (classFilter p c) →ₗ[ℂ] ℂ)
    (hE : ∀ f c (r : (data f c).rational), (data f c).coeffE (data f c).m r =
      IE f c ((data f c).basis r))
    (hI : ∀ f c (r : (data f c).rational), (data f c).coeff (data f c).m r =
      I f c ((data f c).basis r))
    (a : H → Γ → ℂ) (ha : ∀ f γ, a f γ = IE f (R.pt γ) (R.dual γ) - I f (R.pt γ) (R.dual γ))
    (cusp : Submodule ℂ Hm) (induced : Set Γ)
    (hcusp : ∀ y, (∀ γ ∈ induced, orbital y γ = 0) → y ∈ cusp)
    (Cf : H → Prop) {𝓛 : Type r} [Fintype 𝓛] (top : 𝓛) (d Iε Il : H → Γ → 𝓛 → ℂ)
    (descent : ∀ f, Cf f → ∀ γ ∈ induced, a f γ = ∑ L, d f γ L * (Iε f γ L - Il f γ L))
    (coeff : ∀ f, Cf f → ∀ γ ∈ induced, d f γ top = 0)
    (induction : ∀ f, Cf f → ∀ γ ∈ induced, ∀ L, L ≠ top → Iε f γ L = Il f γ L) (f : H) :
    ∃ y, orbital y = a f ∧ (Cf f → y ∈ cusp) := by
  obtain ⟨⟨ε, hε, -⟩, hall⟩ := centralEpsilon_of_ordinaryGerms hC O hZ hS P hloc hht hfin g hg
    Φ hΦ κ data bounded
  refine R.exists_lift ε (fun c f => (data f c).singular) (hall ε hε).2 a (fun f γ => ?_) cusp
    induced hcusp Cf (fun f hf γ hγ => ?_) f
  · rw [ha, OrdinaryGermData.singular_eq_sub _ (IE f (R.pt γ)) (I f (R.pt γ)) (hE f _) (hI f _),
      LinearMap.sub_apply]
  · rw [descent f hf γ hγ]
    exact descent_sum_eq_zero top (d f γ) (fun L => Iε f γ L - Il f γ L) (coeff f hf γ hγ)
      fun L hL => sub_eq_zero.mpr (induction f hf γ hγ L hL)

/-- Arthur, *A stable trace formula III*, Proposition 3.1(b) and (b′) at a place, in the form of a
local representative on the Levi subgroup. Here the orbital chart is that of the stable orbital
integrals and the germ data are those of `centralEpsilon_of_stableGerms`. Suppose that at each
argument `γ` the stable distribution `S^G_M(γ, f)` is the value at `dual γ` of a linear form
`SG f (pt γ)` on the stable local dual whose values on the basis are the coefficients of the
datum of the given Levi subgroup, and that `a f γ` is this value (3.2), (3.2′). Suppose that at
the induced arguments the descent formula holds, with vanishing coefficient `e` of the top Levi
subgroup and with vanishing terms `Sl` of the other Levi subgroups. Then every test `f` has a
cuspidal representative: a test `y` of the Levi subgroup with stable orbital values `a f`,
cuspidal whenever `Cf f`. -/
theorem weighted_of_stableGerms
    (hC : Ordinary.Local.StableGermCancellationStatement.{w,l,k,z})
    [SMul Z ι] [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    (hZ : IsCentralTranslation O Z ζ) (hS : ∀ i, ∃ (z : Z) (j : ι), j ∈ S ∧ z • j = i)
    (P : OrbitalSpace (centralCompactTests O Z ζ S) p)
    (hloc : IsLocallyConstant hY) (hht : ∀ j : S, O.ht j = hY (p j))
    (hfin : ∀ c, FiniteDimensional ℂ (LocalTests (centralCompactTests O Z ζ S) (classFilter p c)))
    (g : Y → Dist (centralCompactTests O Z ζ S) →ₗ[ℂ] Dist (centralCompactTests O Z ζ S))
    (hg : ∀ c, IsGerm (centralCompactTests O Z ζ S) (classFilter p c) (g c))
    {H : Type t} [AddCommGroup H] [Module ℂ H] (Φ : H →ₗ[ℂ] (ι → ℂ))
    (hΦ : ∀ f (z : Z) i, Φ f (z • i) = (ζ z : ℂ)⁻¹ * Φ f i)
    (κ : H →ₗ[ℂ] (centralTests O Z ζ).Q)
    (data : ∀ f c, StableGermData.{u,w,l,k,z} (hg c) fun j : S => Φ f j.val)
    (bounded : ∀ f, ∃ K : Set Y, IsCompact K ∧
      ∀ j : S, Φ f j.val + (centralTests O Z ζ).eval j.val (κ f) ≠ 0 → p j ∈ K)
    (R : LeviRealization O Z ζ S p hY orbital)
    (SG : ∀ (_ : H) c, geometricAt (centralCompactTests O Z ζ S) (classFilter p c) →ₗ[ℂ] ℂ)
    (hSG : ∀ f c r, (data f c).coeff (data f c).m (data f c).e₀ r = SG f c ((data f c).basis r))
    (a : H → Γ → ℂ) (ha : ∀ f γ, a f γ = SG f (R.pt γ) (R.dual γ))
    (cusp : Submodule ℂ Hm) (induced : Set Γ)
    (hcusp : ∀ y, (∀ γ ∈ induced, orbital y γ = 0) → y ∈ cusp)
    (Cf : H → Prop) {𝓛 : Type r} [Fintype 𝓛] (top : 𝓛) (e Sl : H → Γ → 𝓛 → ℂ)
    (descent : ∀ f, Cf f → ∀ γ ∈ induced, a f γ = ∑ L, e f γ L * Sl f γ L)
    (coeff : ∀ f, Cf f → ∀ γ ∈ induced, e f γ top = 0)
    (vanish : ∀ f, Cf f → ∀ γ ∈ induced, ∀ L, L ≠ top → Sl f γ L = 0) (f : H) :
    ∃ y, orbital y = a f ∧ (Cf f → y ∈ cusp) := by
  obtain ⟨⟨ε, hε, -⟩, hall⟩ := centralEpsilon_of_stableGerms hC O hZ hS P hloc hht hfin g hg
    Φ hΦ κ data bounded
  refine R.exists_lift ε (fun c f => (data f c).singular) (hall ε hε).2 a (fun f γ => ?_) cusp
    induced hcusp Cf (fun f hf γ hγ => ?_) f
  · rw [ha, StableGermData.singular_eq _ (SG f (R.pt γ)) (hSG f _)]
  · rw [descent f hf γ hγ]
    exact descent_sum_eq_zero top (e f γ) (Sl f γ) (coeff f hf γ hγ) (vanish f hf γ hγ)

end Lifts

end Langlands.Stabilization.Geometric
