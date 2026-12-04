import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzHeckeTraceInputs
import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzHeckeModel
import Langlands.Shimura.Unitary.KottwitzSphericalExistenceStatements
import Langlands.Shimura.Unitary.KottwitzGoodPrimesFactorization
import Langlands.Shimura.Unitary.KottwitzGoodPrimesProof
import Langlands.Shimura.Unitary.UnramifiedChartHeckeProof
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof

/-! # Kottwitz's (5.1)–(5.5) for the Hecke-projected cohomology from local and global inputs

This module reduces `RightFrame.CMHarrisKottwitzHeckeTraceStatement` (Kottwitz 1992, Invent.
Math. 108, §5, printed pp. 661–663) to the following propositions.

* `CMHarrisTowerSemisimpleHeckeModelStatement` (module `HarrisTaylorCMKottwitzHeckeModel`):
  it gives the finiteness of the fixed vectors `N^i_λ` of the tower.
* `RightFrame.CMHarrisKottwitzHeckeFrobeniusTraceStatement` (this module): the point count
  (5.1), the fundamental lemma (5.2) and the trace formula (5.3) combined with Lemma 3.2 and
  Matsushima's formula: at almost every prime `p₀` where the level is a chart level times a
  prime-to-`p₀` group,
  `n · ∑ (-1)^i tr(h ∘ Φ_v^j | N^i_λ) = ∑ (-1)^i tr(h ∘ f_j | N^i_λ)` for Kottwitz's
  function `f_j` at `p₀`. The factor `n` is Kottwitz's archimedean factor `N_∞` for the
  Harris signatures.
* `RightFrame.CMHarrisKottwitzSpectralIsolationStatement` (this module): Kottwitz's (5.4) with
  Lemma 4.2 for an isolating Hecke function `h` for `π_f`:
  `∑ (-1)^i tr(h ∘ f | N^i_λ) = n · a · tr(f | π_{p₀}^{K_{p₀}})` for every spherical
  function `f` at almost every prime `p₀`, with one integer `a`.
* `KottwitzLocal.SphericalBaseChangeExistenceStatement` and
  `KottwitzLocal.FramePolynomialExistenceStatement` (module
  `Langlands.Shimura.Unitary.KottwitzSphericalExistenceStatements`): existence of `f_j` and of
  a right-frame Kottwitz polynomial over the field of definition.
* `KottwitzLocal.SphericalTraceIdentity` (module `KottwitzSphericalTrace`):
  `tr(f_j | π_{p₀}^{K_{p₀}})` is the `j`-th power sum of the roots of the right-frame Kottwitz
  polynomial.

The local Hecke algebra at `p₀` acts on the vectors of a representation of `G(𝔸_f)` fixed by a
level `J = L_p × K^{p₀}` through the inclusion `G(ℚ_{p₀}) → G(𝔸_f)`
(`KottwitzUnramified.splitLocalHeckeAction`). The theorem
`RightFrame.cmHarrisKottwitzHeckeTrace_of_inputs` is the reduction. See
`HarrisTaylorCMKottwitzHeckeTraceReduction.md`.
-/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzUnramified

open Langlands.Global

/-! ## The inclusions of `G(ℚ_{p₀})` and `G(𝔸_f^{p₀})` in `G(𝔸_f)` -/

section Inclusions

variable (p₀ : ℕ) [Fact p₀.Prime]
variable {A : Type} [Ring A] [Algebra ℚ A] (τ : AlgebraInvolution ℚ A) [Module.Finite ℚ A]

/-- The inclusion `x ↦ (x, 1)` of `G(ℚ_{p₀})` in `G(𝔸_f) ≃ G(ℚ_{p₀}) × G(𝔸_f^{p₀})`. -/
def localInclusion :
    τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀)) →* τ.FiniteAdelicPoints :=
  (localSplit p₀ τ).symm.toMulEquiv.toMonoidHom.comp (MonoidHom.inl _ _)

/-- The inclusion `y ↦ (1, y)` of `G(𝔸_f^{p₀})` in `G(𝔸_f) ≃ G(ℚ_{p₀}) × G(𝔸_f^{p₀})`. -/
def awayInclusion : τ.PrimeToPoints p₀ →* τ.FiniteAdelicPoints :=
  (localSplit p₀ τ).symm.toMulEquiv.toMonoidHom.comp (MonoidHom.inr _ _)

theorem localInclusion_apply (x : τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀))) :
    localInclusion p₀ τ x = (localSplit p₀ τ).symm (x, 1) :=
  rfl

theorem awayInclusion_apply (y : τ.PrimeToPoints p₀) :
    awayInclusion p₀ τ y = (localSplit p₀ τ).symm (1, y) :=
  rfl

theorem localInclusion_mul_awayInclusion
    (x : τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀))) (y : τ.PrimeToPoints p₀) :
    localInclusion p₀ τ x * awayInclusion p₀ τ y = (localSplit p₀ τ).symm (x, y) := by
  rw [localInclusion_apply, awayInclusion_apply, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

theorem awayInclusion_mul_localInclusion
    (x : τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀))) (y : τ.PrimeToPoints p₀) :
    awayInclusion p₀ τ y * localInclusion p₀ τ x = (localSplit p₀ τ).symm (x, y) := by
  rw [localInclusion_apply, awayInclusion_apply, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

/-- Every `g ∈ G(𝔸_f)` is `(g_{p₀}, 1) · (1, g^{p₀})`. -/
theorem localInclusion_mul_awayInclusion_localSplit (g : τ.FiniteAdelicPoints) :
    localInclusion p₀ τ (localSplit p₀ τ g).1 * awayInclusion p₀ τ (localSplit p₀ τ g).2 = g := by
  rw [localInclusion_mul_awayInclusion, Prod.mk.eta, ContinuousMulEquiv.symm_apply_apply]

theorem finiteLocalMap_awayInclusion (y : τ.PrimeToPoints p₀) :
    τ.finiteLocalMap (rationalPrimePlace p₀) (awayInclusion p₀ τ y) = 1 := by
  rw [← localSplit_apply_fst, awayInclusion_apply, ContinuousMulEquiv.apply_symm_apply]

theorem finiteAdelicPointsSplit_awayInclusion_snd (y : τ.PrimeToPoints p₀) :
    (τ.finiteAdelicPointsSplit p₀ (Fact.out : p₀.Prime).ne_zero (awayInclusion p₀ τ y)).2 = y := by
  change (localSplit p₀ τ (awayInclusion p₀ τ y)).2 = y
  rw [awayInclusion_apply, ContinuousMulEquiv.apply_symm_apply]

variable {p₀ τ} {J : Subgroup τ.FiniteAdelicPoints}
  {Lp : Subgroup (τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀)))}
  {Kaway : Subgroup (τ.PrimeToPoints p₀)}

theorem localInclusion_mem
    (hsplit : J.map (τ.finiteAdelicPointsSplit p₀
        (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap (τ.dividingLocalMap p₀
        ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)
    {x : τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀))} (hx : x ∈ Lp) :
    localInclusion p₀ τ x ∈ J := by
  obtain ⟨j, hj, hje⟩ := exists_mem_localSplit_eq p₀ τ hsplit hx
  rw [localInclusion_apply, ← hje, ContinuousMulEquiv.symm_apply_apply]
  exact hj

theorem awayInclusion_mem
    (hsplit : J.map (τ.finiteAdelicPointsSplit p₀
        (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap (τ.dividingLocalMap p₀
        ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)
    {y : τ.PrimeToPoints p₀} (hy : y ∈ Kaway) :
    awayInclusion p₀ τ y ∈ J := by
  have hmem : ((1 : τ.DividingPoints p₀), y) ∈ J.map (τ.finiteAdelicPointsSplit p₀
      (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom := by
    rw [hsplit]
    exact Subgroup.mem_prod.2 ⟨one_mem _, hy⟩
  obtain ⟨j, hj, hje⟩ := Subgroup.mem_map.1 hmem
  have hje' : τ.finiteAdelicPointsSplit p₀ (Fact.out : p₀.Prime).ne_zero j = (1, y) := hje
  have hloc : localSplit p₀ τ j = (1, y) := by
    rw [localSplit_apply, hje', map_one]
  rw [awayInclusion_apply, ← hloc, ContinuousMulEquiv.symm_apply_apply]
  exact hj

theorem localSplit_fst_mem
    (hsplit : J.map (τ.finiteAdelicPointsSplit p₀
        (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap (τ.dividingLocalMap p₀
        ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)
    {g : τ.FiniteAdelicPoints} (hg : g ∈ J) : (localSplit p₀ τ g).1 ∈ Lp := by
  have h : (localSplit p₀ τ g).1 ∈ (Lp : Set (τ.Points (FiniteCompletion ℚ
      (rationalPrimePlace p₀)))) := by
    rw [coe_eq_image_localSplit_fst p₀ τ hsplit]
    exact ⟨g, hg, rfl⟩
  exact h

theorem localSplit_snd_mem
    (hsplit : J.map (τ.finiteAdelicPointsSplit p₀
        (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap (τ.dividingLocalMap p₀
        ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)
    {g : τ.FiniteAdelicPoints} (hg : g ∈ J) : (localSplit p₀ τ g).2 ∈ Kaway := by
  have hmem : τ.finiteAdelicPointsSplit p₀ (Fact.out : p₀.Prime).ne_zero g ∈
      J.map (τ.finiteAdelicPointsSplit p₀
        (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom := ⟨g, hg, rfl⟩
  rw [hsplit] at hmem
  exact (Subgroup.mem_prod.1 hmem).2

end Inclusions

/-! ## The local Hecke algebra on vectors fixed by a split level -/

section LocalHecke

variable {p₀ : ℕ} [Fact p₀.Prime]
variable {A : Type} [Ring A] [Algebra ℚ A] {τ : AlgebraInvolution ℚ A} [Module.Finite ℚ A]
variable {J : Subgroup τ.FiniteAdelicPoints}
  {Lp : Subgroup (τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀)))}
  {Kaway : Subgroup (τ.PrimeToPoints p₀)}
variable {R : Type*} [Field R] [CharZero R] {V : Type*} [AddCommGroup V] [Module R V]
  (ρ : Representation R τ.FiniteAdelicPoints V)

omit [CharZero R] in
/-- A vector fixed by `J = L_p × K^{p₀}` is fixed by `L_p ⊆ G(ℚ_{p₀})` acting through the local
inclusion. -/
theorem fixedVectors_le_localInclusion
    (hsplit : J.map (τ.finiteAdelicPointsSplit p₀
        (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap (τ.dividingLocalMap p₀
        ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway) :
    fixedVectors ρ J ≤ fixedVectors (ρ.comp (localInclusion p₀ τ)) Lp := by
  intro v hv
  refine (Representation.mem_invariants _ _).2 fun x => ?_
  exact (Representation.mem_invariants _ _).1 hv ⟨_, localInclusion_mem hsplit x.2⟩

/-- The local Hecke operators commute with the action of `G(𝔸_f^{p₀})`. -/
theorem awayInclusion_sphericalHeckeAction (f : LevelHecke.LevelHeckeAlgebra ℚ Lp)
    (v : fixedVectors (ρ.comp (localInclusion p₀ τ)) Lp) (y : τ.PrimeToPoints p₀)
    (hv : ρ (awayInclusion p₀ τ y) v = v) :
    ρ (awayInclusion p₀ τ y)
        (KottwitzLocal.sphericalHeckeAction (ρ.comp (localInclusion p₀ τ)) f v) =
      KottwitzLocal.sphericalHeckeAction (ρ.comp (localInclusion p₀ τ)) f v := by
  rw [KottwitzLocal.sphericalHeckeAction, LevelHecke.heckeAct_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun q _ => ?_
  rw [map_smul, MonoidHom.comp_apply, ← Module.End.mul_apply, ← map_mul,
    awayInclusion_mul_localInclusion, ← localInclusion_mul_awayInclusion, map_mul,
    Module.End.mul_apply, hv]

/-- The local spherical Hecke operator of `f ∈ H(G(ℚ_{p₀}), L_p)` on the vectors fixed by
`J = L_p × K^{p₀}`: the action of `f` on the `L_p`-fixed vectors of `G(ℚ_{p₀})` acting through
the local inclusion, which preserves the `J`-fixed vectors. -/
def splitLocalHeckeAction
    (hsplit : J.map (τ.finiteAdelicPointsSplit p₀
        (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap (τ.dividingLocalMap p₀
        ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)
    (f : LevelHecke.LevelHeckeAlgebra ℚ Lp) : Module.End R (fixedVectors ρ J) :=
  LinearMap.codRestrict (fixedVectors ρ J)
    ((fixedVectors (ρ.comp (localInclusion p₀ τ)) Lp).subtype ∘ₗ
      KottwitzLocal.sphericalHeckeAction (ρ.comp (localInclusion p₀ τ)) f ∘ₗ
        Submodule.inclusion (fixedVectors_le_localInclusion ρ hsplit))
    (fun v => by
      refine (Representation.mem_invariants _ _).2 fun g => ?_
      set w := KottwitzLocal.sphericalHeckeAction (ρ.comp (localInclusion p₀ τ)) f
        (Submodule.inclusion (fixedVectors_le_localInclusion ρ hsplit) v)
      change ρ (g : τ.FiniteAdelicPoints) (w : V) = w
      have hg := localInclusion_mul_awayInclusion_localSplit p₀ τ (g : τ.FiniteAdelicPoints)
      have hy : ρ (awayInclusion p₀ τ (localSplit p₀ τ g).2) w = w :=
        awayInclusion_sphericalHeckeAction ρ f _ _
          ((Representation.mem_invariants _ _).1 v.2
            ⟨_, awayInclusion_mem hsplit (localSplit_snd_mem hsplit g.2)⟩)
      have hx : ρ (localInclusion p₀ τ (localSplit p₀ τ g).1) w = w :=
        (Representation.mem_invariants _ _).1 w.2 ⟨_, localSplit_fst_mem hsplit g.2⟩
      rw [← hg, map_mul, Module.End.mul_apply, hy, hx])

theorem splitLocalHeckeAction_coe
    (hsplit : J.map (τ.finiteAdelicPointsSplit p₀
        (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap (τ.dividingLocalMap p₀
        ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)
    (f : LevelHecke.LevelHeckeAlgebra ℚ Lp) (v : fixedVectors ρ J) :
    (splitLocalHeckeAction ρ hsplit f v : V) =
      KottwitzLocal.sphericalHeckeAction (ρ.comp (localInclusion p₀ τ)) f
        (Submodule.inclusion (fixedVectors_le_localInclusion ρ hsplit) v) :=
  rfl

end LocalHecke

/-! ## Admissibility of the local component of a factorizable representation -/

section Admissible

variable {p₀ : ℕ} [Fact p₀.Prime]
variable {A : Type} [Ring A] [Algebra ℚ A] {τ : AlgebraInvolution ℚ A} [Module.Finite ℚ A]
variable {J : Subgroup τ.FiniteAdelicPoints}
  {Lp : Subgroup (τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀)))}
  {Kaway : Subgroup (τ.PrimeToPoints p₀)}
variable {k : Type*} [Field k] {Vp Va : Type*} [AddCommGroup Vp] [Module k Vp]
  [AddCommGroup Va] [Module k Va]

/-- The coordinate `x ⊗ y ↦ b^*_i(x) y` of `Vp ⊗ Va` along the `i`-th vector of a basis `b`
of `Vp`. -/
private def leftCoordinate {ι : Type*} (b : Module.Basis ι k Vp) (i : ι) :
    Vp ⊗[k] Va →ₗ[k] Va :=
  TensorProduct.lid k Va ∘ₗ (b.coord i).rTensor Va

private theorem leftCoordinate_tmul {ι : Type*} (b : Module.Basis ι k Vp) (i : ι)
    (x : Vp) (y : Va) : leftCoordinate (Va := Va) b i (x ⊗ₜ y) = b.coord i x • y := by
  simp [leftCoordinate]

/-- The coordinates commute with endomorphisms of the right factor. -/
private theorem leftCoordinate_map {ι : Type*} (b : Module.Basis ι k Vp) (i : ι)
    (f : Va →ₗ[k] Va) (t : Vp ⊗[k] Va) :
    leftCoordinate b i (TensorProduct.map LinearMap.id f t) = f (leftCoordinate b i t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [leftCoordinate_tmul]
  | add s t hs ht => simp only [map_add, hs, ht]

/-- A vector of `Vp ⊗ Va` with vanishing coordinates is zero. -/
private theorem eq_zero_of_leftCoordinate {ι : Type*} (b : Module.Basis ι k Vp)
    (t : Vp ⊗[k] Va) (h : ∀ i, leftCoordinate b i t = 0) : t = 0 := by
  classical
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  ext i
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply, map_zero, Finsupp.zero_apply]
  exact h i

variable (ρp : Representation k (τ.Points (FiniteCompletion ℚ (rationalPrimePlace p₀))) Vp)
  (ρa : Representation k (τ.PrimeToPoints p₀) Va)

/-- Let `G(𝔸_f)` act on `Vp ⊗ Va` through `G(𝔸_f) → G(ℚ_{p₀})` on `Vp` and through
`G(𝔸_f) → G(𝔸_f^{p₀})` on `Va`. If `J = L_p × K^{p₀}` fixes a nonzero vector of `Vp ⊗ Va`, then
`K^{p₀}` fixes a nonzero vector of `Va`. -/
theorem fixedVectors_ne_bot_of_tprod_away
    (hsplit : J.map (τ.finiteAdelicPointsSplit p₀
        (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap (τ.dividingLocalMap p₀
        ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)
    (h : fixedVectors (Representation.tprod
      (ρp.comp (τ.finiteLocalMap (rationalPrimePlace p₀)).toMonoidHom)
      (ρa.comp ((MonoidHom.snd _ _).comp
        (τ.finiteAdelicPointsSplit p₀ (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom)))
      J ≠ ⊥) :
    fixedVectors ρa Kaway ≠ ⊥ := by
  obtain ⟨t, ht, hne⟩ := (Submodule.ne_bot_iff _).1 h
  let b := Module.Free.chooseBasis k Vp
  intro hbot
  apply hne
  refine eq_zero_of_leftCoordinate b t fun i => ?_
  have hmem : leftCoordinate b i t ∈ fixedVectors ρa Kaway := by
    refine (Representation.mem_invariants _ _).2 fun y => ?_
    have htg : Representation.tprod
        (ρp.comp (τ.finiteLocalMap (rationalPrimePlace p₀)).toMonoidHom)
        (ρa.comp ((MonoidHom.snd _ _).comp
          (τ.finiteAdelicPointsSplit p₀ (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom))
        (awayInclusion p₀ τ y) t = t :=
      (Representation.mem_invariants _ _).1 ht ⟨_, awayInclusion_mem hsplit y.2⟩
    have h1 : (ρp.comp (τ.finiteLocalMap (rationalPrimePlace p₀)).toMonoidHom)
        (awayInclusion p₀ τ y) = LinearMap.id := by
      change ρp (τ.finiteLocalMap (rationalPrimePlace p₀) (awayInclusion p₀ τ y)) = _
      rw [finiteLocalMap_awayInclusion, map_one]
      rfl
    have h2 : (ρa.comp ((MonoidHom.snd _ _).comp
        (τ.finiteAdelicPointsSplit p₀ (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom))
        (awayInclusion p₀ τ y) = ρa y := by
      change ρa (τ.finiteAdelicPointsSplit p₀ (Fact.out : p₀.Prime).ne_zero
        (awayInclusion p₀ τ y)).2 = _
      rw [finiteAdelicPointsSplit_awayInclusion_snd]
    rw [Representation.tprod_apply, h1, h2] at htg
    change ρa y (leftCoordinate b i t) = leftCoordinate b i t
    rw [← leftCoordinate_map, htg]
  rw [hbot] at hmem
  exact (Submodule.mem_bot k).1 hmem

/-- **Admissibility of the local component.** Let `ρ_{p₀} ⊗ ρ^{p₀}` be an admissible
representation of `G(𝔸_f)` with a nonzero vector fixed by an open subgroup `J = L_p × K^{p₀}`.
If `ρ_{p₀}` is smooth, it is admissible: for an open subgroup `O` of `G(ℚ_{p₀})` and a nonzero
`K^{p₀}`-fixed vector `w` of `ρ^{p₀}`, the map `v ↦ v ⊗ w` embeds the `O`-fixed vectors of
`ρ_{p₀}` in the vectors of `ρ_{p₀} ⊗ ρ^{p₀}` fixed by the open subgroup `J ∩ O`. -/
theorem isAdmissible_of_tprod (J : OpenSubgroup τ.FiniteAdelicPoints)
    (hsplit : J.toSubgroup.map (τ.finiteAdelicPointsSplit p₀
        (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap (τ.dividingLocalMap p₀
        ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)
    (hsmooth : IsSmooth ρp)
    (hadm : IsAdmissible (Representation.tprod
      (ρp.comp (τ.finiteLocalMap (rationalPrimePlace p₀)).toMonoidHom)
      (ρa.comp ((MonoidHom.snd _ _).comp
        (τ.finiteAdelicPointsSplit p₀ (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom))))
    (hfix : fixedVectors (Representation.tprod
      (ρp.comp (τ.finiteLocalMap (rationalPrimePlace p₀)).toMonoidHom)
      (ρa.comp ((MonoidHom.snd _ _).comp
        (τ.finiteAdelicPointsSplit p₀ (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom)))
      J.toSubgroup ≠ ⊥) :
    IsAdmissible ρp := by
  refine ⟨hsmooth, fun O => ?_⟩
  obtain ⟨w, hw, hw0⟩ :=
    (Submodule.ne_bot_iff _).1 (fixedVectors_ne_bot_of_tprod_away ρp ρa hsplit hfix)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k Va, φ w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hw0 ((Module.forall_dual_apply_eq_zero_iff k w).1 hcon)
  let O' : OpenSubgroup τ.FiniteAdelicPoints :=
    J ⊓ O.comap (τ.finiteLocalMap (rationalPrimePlace p₀)).toMonoidHom
      (τ.finiteLocalMap (rationalPrimePlace p₀)).continuous
  have hfin := hadm.2 O'
  have hinv : ∀ v : fixedVectors ρp O.toSubgroup, ((v : Vp) ⊗ₜ[k] w) ∈
      fixedVectors (Representation.tprod
        (ρp.comp (τ.finiteLocalMap (rationalPrimePlace p₀)).toMonoidHom)
        (ρa.comp ((MonoidHom.snd _ _).comp
          (τ.finiteAdelicPointsSplit p₀ (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom)))
        O'.toSubgroup := by
    intro v
    refine (Representation.mem_invariants _ _).2 fun g => ?_
    have hgJ : (g : τ.FiniteAdelicPoints) ∈ J := g.2.1
    have hgO : τ.finiteLocalMap (rationalPrimePlace p₀) g ∈ O := g.2.2
    have h1 : ρp (τ.finiteLocalMap (rationalPrimePlace p₀) g) v = v :=
      (Representation.mem_invariants _ _).1 v.2 ⟨_, hgO⟩
    have h2 : ρa (τ.finiteAdelicPointsSplit p₀ (Fact.out : p₀.Prime).ne_zero g).2 w = w :=
      (Representation.mem_invariants _ _).1 hw ⟨_, localSplit_snd_mem hsplit hgJ⟩
    change TensorProduct.map _ _ ((v : Vp) ⊗ₜ[k] w) = (v : Vp) ⊗ₜ[k] w
    rw [TensorProduct.map_tmul]
    exact congrArg₂ (· ⊗ₜ[k] ·) h1 h2
  let ι : fixedVectors ρp O.toSubgroup →ₗ[k] fixedVectors (Representation.tprod
      (ρp.comp (τ.finiteLocalMap (rationalPrimePlace p₀)).toMonoidHom)
      (ρa.comp ((MonoidHom.snd _ _).comp
        (τ.finiteAdelicPointsSplit p₀ (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom)))
      O'.toSubgroup :=
    LinearMap.codRestrict _
      ((TensorProduct.mk k Vp Va).flip w ∘ₗ (fixedVectors ρp O.toSubgroup).subtype) hinv
  refine Module.Finite.of_injective ι ((injective_iff_map_eq_zero ι).2 fun v hv => ?_)
  have h0 : ((v : Vp) ⊗ₜ[k] w) = 0 := congrArg Subtype.val hv
  have h1 := congrArg ((TensorProduct.rid k Vp).toLinearMap ∘ₗ φ.lTensor Vp) h0
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul,
    map_zero] at h1
  exact Subtype.ext ((smul_eq_zero.1 h1).resolve_left hφ)

end Admissible

end Langlands.Shimura.KottwitzUnramified

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower
open Langlands.Shimura.IsotypicGaloisAction
open Langlands.Shimura.ContinuousIsotypicGaloisRepresentation
open Langlands.GaloisRepresentation (chosenClosureEmbedding padicAlgClComplexEquiv
  coefficientCompletionEmbedding geometricFrobeniusLift)
open Langlands.Shimura.DecompositionGroupAction (geometricFrobenius localRestriction)
open Langlands.Shimura.LevelHecke (LevelHeckeAlgebra heckeModelExtendScalars)
open Langlands.Shimura.HeckeMultiplicityGaloisRepresentation (fixedVectorsHeckeMap)
open Langlands.Shimura.KottwitzUnramified (UnramifiedChart LocalPoints SqrtPrime)
open Langlands.Shimura.KottwitzDual (IsKottwitzFramePolynomial)
open Langlands.Cohomology.Weights
open Langlands.AlgebraicGeometry

/-- The prime number of a finite place of `ℚ`. -/
private theorem primesEquiv_rationalPrimePlace (p : ℕ) [Fact p.Prime] :
    ((Rat.HeightOneSpectrum.primesEquiv (rationalPrimePlace p) : Nat.Primes) : ℕ) = p := by
  unfold rationalPrimePlace
  exact congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply _)

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)
  (U : SmallCMLevel D)

set_option hygiene false in
/-- Harris's CM-type section `Φ`. -/
local notation "Φ" => harrisCMSection E (algebraMap L F) τ₀

set_option hygiene false in
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀

set_option hygiene false in
local notation "levelSheaf(" ℓ ", " U' ")" =>
  EtaleDerivedSections.ModuleSheaf ((cmGeometricSchemeTower D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q).obj U')
      (HarrisCoefficientIntegers K ℓ)

set_option hygiene false in
local notation "derivedInstances(" ℓ ")" =>
  ∀ U' : SmallCMLevel D, HasDerivedCategory.{wS} (levelSheaf(ℓ, U'))

set_option hygiene false in
/-- The ordinary level `K_U` of `U`. -/
local notation "KU" => (inverseOpposite U.obj).subgroup

set_option hygiene false in
/-- The tower `H^i(S, W)_λ` with its actions of `GG(A_f)` and `Gal(F̄/F)`. -/
local notation "tower(" i ")" => cmHarrisLambdaTowerCohomology D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid
  lam i

set_option hygiene false in
/-- The tower `H^i(S, W)_λ ⊗_{K_λ} M`. -/
local notation "towerScalars(" i ", " M ")" => cmHarrisLambdaTowerExtendScalars D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
  hRigid lam i M

set_option hygiene false in
/-- The vectors `N^i_λ` of `H^i(S, W)_λ ⊗_{K_λ} K_λ` fixed by the ordinary level of `U`. -/
local notation "towerFixed(" i ")" =>
  fixedVectors (towerScalars(i, FiniteCompletion K lam.1)).V.representation KU

set_option hygiene false in
/-- The chosen geometric Frobenius element of `Gal(F̄/F)` at the place `v` of `F`. -/
local notation "frobAt(" v ")" =>
  localRestriction v (chosenClosureEmbedding (NumberField.FinitePlace.embedding (K := F) v))
    (geometricFrobeniusLift v)

set_option hygiene false in
/-- The place `v` of `F` determined by `θ`, via `Φ τ₁ : F → ℂ`. -/
local notation "vθ" => (harrisPlace p₀ θ (Φ C.distinguished)).1

set_option hygiene false in
local notation "heckeGaloisTrace(" i ", " s ", " c ", " γ ")" =>
  cmHarrisTowerFixedHeckeGaloisTrace D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam i s c γ

set_option hygiene false in
local notation "heckeTraceAt(" s ", " c ", " v ", " a' ", " P ")" =>
  CMHarrisKottwitzHeckeTraceAt D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam s c v a' P

/-! ## The trace of a Hecke element times a local spherical function -/

section LocalTrace

variable (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
  (lam : FinitePlacesAbove K ℓ)

local notation "Rλ" => FiniteCompletion K lam.1

/-- `tr(h_λ ∘ f | N^i_λ)`: at a prime `p₀` where the ordinary level of `U` is
`K_U = L_p × K^{p₀}`, the trace over `K_λ` of a spherical function `f ∈ H(G(ℚ_{p₀}), L_p)`
with rational values, acting on the vectors `N^i_λ` of `H^i(S, W)_λ ⊗_{K_λ} K_λ` fixed by `K_U`
through `KottwitzUnramified.splitLocalHeckeAction`, followed by the Hecke element
`h = ∑_{g ∈ s} c(g) [K_U g K_U]`. For Kottwitz's function `f = f_j` this is the trace
`tr(f^p f_j)` of the spectral side of Kottwitz (1992), (5.3)–(5.4), printed pp. 662–663, in
the form of Matsushima's formula. -/
def cmHarrisTowerFixedHeckeLocalTrace (i : ℕ)
    (s : Finset D.rationalInvolution.FiniteAdelicPoints)
    (c : D.rationalInvolution.FiniteAdelicPoints → K) {p₀ : ℕ} [Fact p₀.Prime]
    {Lp : Subgroup (D.rationalInvolution.Points (FiniteCompletion ℚ (rationalPrimePlace p₀)))}
    {Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p₀)}
    (hsplit : (inverseOpposite U.obj).subgroup.map
        (D.rationalInvolution.finiteAdelicPointsSplit p₀
          (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap (D.rationalInvolution.dividingLocalMap p₀
        ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)
    (f : LevelHeckeAlgebra ℚ Lp) : Rλ :=
  haveI : CharZero Rλ := charZero_of_injective_algebraMap (algebraMap K Rλ).injective
  LinearMap.trace Rλ (towerFixed(i))
    (DistribSMul.toLinearMap Rλ (towerFixed(i))
        (levelHeckeCombination (inverseOpposite U.obj) Rλ s c) ∘ₗ
      KottwitzUnramified.splitLocalHeckeAction
        (towerScalars(i, FiniteCompletion K lam.1)).V.representation hsplit f)

end LocalTrace

set_option hygiene false in
local notation "localTrace(" i ", " s ", " c ", " hs ", " f ")" =>
  cmHarrisTowerFixedHeckeLocalTrace D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam i s c hs f

/-! ## The global inputs -/

set_option linter.unusedVariables false in
/-- **Kottwitz (1992), (5.1)–(5.3), with Lemma 3.2 and Matsushima's formula**, on the Harris
CM tower at level `U`. Assume that every nonzero element of `A` is a unit, that `3 ≤ n` or
there is a real place other than the distinguished one, and that `ρ` is irreducible over `K̄`.
For every Hecke element `h = ∑_{g ∈ s} c(g) [K_U g K_U]` over `K` there is a finite set `S` of
primes with the following property. Let `p₀ ∉ S` be a prime unramified in `F`, `c'` an
unramified chart at `p₀` whose level `L_p` gives `K_U = L_p × K^{p₀}`, `θ : ℂ → ℚ̄_{p₀}`,
`j > 0`, and `f_j` the function of a spherical base change for a test datum `T` of degree `j`
(`KottwitzLocal.SphericalBaseChange`). Then for every coefficient place `λ` above `ℓ ≠ p₀`,
`n · ∑_{i ≤ 2(n - 1)} (-1)^i tr(h_λ ∘ Φ_v^j | N^i_λ) =
∑_{i ≤ 2(n - 1)} (-1)^i tr(h_λ ∘ f_j | N^i_λ)`,
where `Φ_v` is the chosen geometric Frobenius at the place `v = vθ` of `F` above `p₀` and `f_j`
acts through `G(ℚ_{p₀}) → G(𝔸_f)` (`cmHarrisTowerFixedHeckeLocalTrace`).

The sum on the left is the Lefschetz number of the Hecke correspondence `h` twisted by
`Φ_v^j`. For `p₀` outside `S`, every `g ∈ s` has `p₀`-component in `L_p`, so
`h = h^{p₀} ⊗ 1_{L_p}`; Kottwitz's point count (5.1), the fundamental lemma (5.2) and the
stabilization of the trace formula (5.3) express the Lefschetz number as
`∑_π m(π) tr π(h^{p₀} f_j f_∞)`, where `f_∞` is the average of the signed pseudo-coefficients
of the discrete-series packet `Π_∞` (printed pp. 659, 661–663). By Lemma 3.2 (printed p. 659),
`tr π_∞(f_∞) = N_∞⁻¹ ∑_i (-1)^i dim H^i(𝔤, K_∞; π_∞ ⊗ ξ)` with
`N_∞ = |Π_∞| · |π_0(G(ℝ)/Z(ℝ))|`, and Matsushima's formula (Borel–Wallach VII.5.2) identifies
`N_∞` times the Lefschetz number with the right side. For the Harris signatures, `(n - 1, 1)`
at the distinguished real place and definite at the others, `|Π_∞| = n`; when `3 ≤ n` or
there is a second real place, every multiplier on `G(ℝ)` is positive, `G(ℝ)/Z(ℝ)` is
connected and `N_∞ = n`. -/
def CMHarrisKottwitzHeckeFrobeniusTraceStatement : Prop :=
  ∀ (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (_hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (_hρ : Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K))))
    (s : Finset D.rationalInvolution.FiniteAdelicPoints)
    (c : D.rationalInvolution.FiniteAdelicPoints → K),
  ∃ S : Finset ℕ, ∀ (p₀ : ℕ) [Fact p₀.Prime], p₀ ∉ S →
    KottwitzUnramified.IsUnramifiedAt (rationalPrimePlace p₀) F →
    ∀ (c' : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p₀) n)
      (Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p₀))
      (hsplit : (inverseOpposite U.obj).subgroup.map
          (D.rationalInvolution.finiteAdelicPointsSplit p₀
            (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
        (c'.level.comap (D.rationalInvolution.dividingLocalMap p₀
          ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)
      (θ : ℂ →+* PadicAlgCl p₀) (j : ℕ), 0 < j →
      ∀ (T : KottwitzLocal.TestDatum.{0, 0, 0, 0} c' θ C.hodgeFunction j)
        (B : KottwitzLocal.SphericalBaseChange hΦ T)
        (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
        [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
        (lam : FinitePlacesAbove K ℓ), ℓ ≠ rationalPrimePlace p₀ →
        (n : FiniteCompletion K lam.1) *
            ∑ i : Fin (2 * (n - 1) + 1), (-1 : FiniteCompletion K lam.1) ^ i.val *
              heckeGaloisTrace(i.val, s, c, frobAt(vθ) ^ j) =
          ∑ i : Fin (2 * (n - 1) + 1), (-1 : FiniteCompletion K lam.1) ^ i.val *
            localTrace(i.val, s, c, hsplit, B.fj)

set_option linter.unusedVariables false in
/-- **Kottwitz (1992), (5.4) with Lemma 4.2**: spectral isolation by Kottwitz's Hecke
function. Under the
hypotheses of `RightFrame.CMHarrisKottwitzHeckeTraceStatement`, for every isolating Hecke
function `h = ∑_{g ∈ s} c(g) [K_U g K_U]` for `π_f` with set `S₁`
(`IsCMHarrisKottwitzIsolatingHeckeDatum`), there are an integer `a` and a finite set `S` of
primes such that at every prime `p₀ ∉ S` unramified in `F`, for every unramified chart `c'` at
`p₀` whose level `L_p` gives `K_U = L_p × K^{p₀}` and every factorization
`π_f ≅ π_{p₀} ⊗ π^{p₀}`, every spherical function `f ∈ H(G(ℚ_{p₀}), L_p)` with rational values
and every coefficient place `λ`,
`∑_{i ≤ 2(n - 1)} (-1)^i tr(h_λ ∘ f | N^i_λ) = n · a · tr(f | π_{p₀}^{L_p})`.

By Matsushima's formula `N^i_λ` is the sum of the `π'^{K_U} ⊗ W^i(π')_λ`. Outside `S₁` the
function `h` is `h^{p₀} ⊗ 1_{L_p}`; it kills `π'^{K_U}` for `π' ≇ π_f`, and on `π_f^{K_U}`
the operator `h ∘ f` has trace
`tr(h^{p₀} | π^{p₀, K^{p₀}}) tr(f | π_{p₀}^{L_p}) = tr(f | π_{p₀}^{L_p})`,
since `π_{p₀}^{L_p}` is a line for the hyperspecial `L_p` and `tr(h | π_f^{K_U}) = 1`. Hence
`n · a = ∑_i (-1)^i dim W^i(π_f)_λ`. By Matsushima's formula on the full PEL moduli scheme and
Lemma 4.2 (Kottwitz 1992, printed p. 660), this alternating sum is
`|ker¹(ℚ, G)| · ∑_{π_∞} m(π_f ⊗ π_∞) ep(π_∞ ⊗ ξ) = N_∞ · |ker¹(ℚ, G)| · a(π_f)`, with
`N_∞ = n` as in `RightFrame.CMHarrisKottwitzHeckeFrobeniusTraceStatement` and the integer
`a(π_f)` of printed p. 657. So `a = |ker¹(ℚ, G)| · a(π_f)`, independent of `λ`. -/
def CMHarrisKottwitzSpectralIsolationStatement : Prop :=
  ∀ (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (_hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (_hρ : Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K))))
    {V : Type} [AddCommGroup V] [Module K V]
    (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)
    (_hadm : Langlands.IsAdmissible πf)
    (_hirr : Representation.IsIrreducible
      ((Module.End.baseChangeHom K (AlgebraicClosure K) V).toMonoidHom.comp πf))
    (_hfix : fixedVectors πf (inverseOpposite U.obj).subgroup ≠ ⊥)
    (s : Finset D.rationalInvolution.FiniteAdelicPoints)
    (c : D.rationalInvolution.FiniteAdelicPoints → K) (S₁ : Finset ℕ)
    (_hiso : IsCMHarrisKottwitzIsolatingHeckeDatum.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid
      U πf s c S₁),
  ∃ (a : ℤ) (S : Finset ℕ), ∀ (p₀ : ℕ) [Fact p₀.Prime], p₀ ∉ S →
    KottwitzUnramified.IsUnramifiedAt (rationalPrimePlace p₀) F →
    ∀ (c' : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p₀) n)
      (Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p₀))
      (hsplit : (inverseOpposite U.obj).subgroup.map
          (D.rationalInvolution.finiteAdelicPointsSplit p₀
            (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
        (c'.level.comap (D.rationalInvolution.dividingLocalMap p₀
          ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)
      (πp : SmoothRep.{0, 0, 0} K (LocalPoints D.toSecondKindInvolution (rationalPrimePlace p₀)))
      (πaway : Rep.{0} K (D.rationalInvolution.PrimeToPoints p₀)),
      Nonempty (πf.Equiv (Representation.tprod
        (πp.representation.comp
          (D.rationalInvolution.finiteLocalMap (rationalPrimePlace p₀)).toMonoidHom)
        (πaway.ρ.comp ((MonoidHom.snd _ _).comp
          (D.rationalInvolution.finiteAdelicPointsSplit p₀
            (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom)))) →
      ∀ (f : LevelHeckeAlgebra ℚ c'.level) (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
        [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
        (lam : FinitePlacesAbove K ℓ),
        ∑ i : Fin (2 * (n - 1) + 1), (-1 : FiniteCompletion K lam.1) ^ i.val *
            localTrace(i.val, s, c, hsplit, f) =
          (n : FiniteCompletion K lam.1) * ((a : FiniteCompletion K lam.1) *
            algebraMap K (FiniteCompletion K lam.1)
              (KottwitzLocal.sphericalHeckeTrace πp.representation f))

/-! ## The reduction -/

omit [IsCMField F] [IsScalarTower E F A] [NumberField K] in
/-- The local component `π_{p₀}` of a factorization `π_f ≅ π_{p₀} ⊗ π^{p₀}` of an admissible
`π_f` with nonzero `K_U`-fixed vectors, at a prime where `K_U = L_p × K^{p₀}`, is admissible. -/
theorem isAdmissible_localComponent {V : Type} [AddCommGroup V] [Module K V]
    (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)
    (hadm : Langlands.IsAdmissible πf)
    (hfix : fixedVectors πf (inverseOpposite U.obj).subgroup ≠ ⊥)
    {p₀ : ℕ} [Fact p₀.Prime]
    {c' : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p₀) n}
    {Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p₀)}
    (hsplit : (inverseOpposite U.obj).subgroup.map
        (D.rationalInvolution.finiteAdelicPointsSplit p₀
          (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (c'.level.comap (D.rationalInvolution.dividingLocalMap p₀
        ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)
    (πp : SmoothRep.{0, 0, 0} K (LocalPoints D.toSecondKindInvolution (rationalPrimePlace p₀)))
    (πaway : Rep.{0} K (D.rationalInvolution.PrimeToPoints p₀))
    (e : πf.Equiv (Representation.tprod
      (πp.representation.comp
        (D.rationalInvolution.finiteLocalMap (rationalPrimePlace p₀)).toMonoidHom)
      (πaway.ρ.comp ((MonoidHom.snd _ _).comp
        (D.rationalInvolution.finiteAdelicPointsSplit p₀
          (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom)))) :
    πp.IsAdmissible :=
  KottwitzUnramified.isAdmissible_of_tprod πp.representation πaway.ρ
    (inverseOpposite U.obj).openSubgroup hsplit πp.isSmooth
    (Langlands.isAdmissible_of_equiv e hadm)
    ((Langlands.fixedVectors_ne_bot_iff_of_equiv e _).1 hfix)

set_option maxHeartbeats 4000000 in
/-- **Reduction of Kottwitz's (5.1)–(5.5) for the Hecke-projected cohomology.** The semisimple
Hecke model (finiteness of `N^i_λ`), the Hecke–Frobenius trace identity, the spectral
isolation, the existence of Kottwitz's test functions `f_j`, Kottwitz's local trace identity
for every `f_j` and the existence of right-frame Kottwitz polynomials over the field of
definition give `RightFrame.CMHarrisKottwitzHeckeTraceStatement`. At a chart prime
`p₀ ∉ S`, for every `k > 0`,
`n · ∑ (-1)^i tr(h ∘ Φ_v^k) = ∑ (-1)^i tr(h ∘ f_k) = n · a · tr(f_k | π_{p₀}^{L_p})`; since
`0 < n` (`CentralSimpleUnitaryData.rank_gt_one`) the factor `n` cancels in `K_λ`, and
`tr(f_k | π_{p₀}^{L_p}) = ∑ z^k`. The auxiliary place is a chart place at a prime outside the
exceptional sets and `T`, with the frame polynomial of `π_{p₀}`. -/
theorem cmHarrisKottwitzHeckeTrace_of_inputs
    (hmodel : CMHarrisTowerSemisimpleHeckeModelStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid
      U)
    (hfrob : CMHarrisKottwitzHeckeFrobeniusTraceStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid
      U)
    (hspec : CMHarrisKottwitzSpectralIsolationStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid
      U)
    (htest : KottwitzLocal.SphericalBaseChangeExistenceStatement.{0, 0, 0, 0}
      D.toSecondKindInvolution n hΦ)
    (hsti : ∀ (p₀ : ℕ) [Fact p₀.Prime]
      (c' : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p₀) n)
      (θ : ℂ →+* PadicAlgCl p₀) (j : ℕ)
      (T : KottwitzLocal.TestDatum.{0, 0, 0, 0} c' θ C.hodgeFunction j)
      (B : KottwitzLocal.SphericalBaseChange hΦ T),
      KottwitzLocal.SphericalTraceIdentity.{0, 0, 0, 0, 0, 0, 0} hΦ B
        (KottwitzDual.harrisCharts_hodgeFunction_add_conjugate hΦ C))
    (hframe : KottwitzLocal.FramePolynomialExistenceStatement.{0, 0, 0, 0, 0}
      D.toSecondKindInvolution n hΦ) :
    CMHarrisKottwitzHeckeTraceStatement.{wS, wR} D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ρ existence geometry hRigid U := by
  classical
  intro hdiv hn hρ V _ _ πf hadm hirr hfix s c S₁ hiso
  have hconj := KottwitzDual.harrisCharts_hodgeFunction_add_conjugate hΦ C
  have hn0 : 0 < n := lt_trans Nat.zero_lt_one D.rank_gt_one
  -- The fixed vectors `N^i_λ` are finite-dimensional.
  have hfin : ∀ (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
      [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
      (lam : FinitePlacesAbove K ℓ) (i : ℕ),
      Module.Finite (FiniteCompletion K lam.1) (towerFixed(i)) := by
    intro ℓ _ _ lam i
    have hmodel' := hmodel hdiv
    beta_reduce at hmodel'
    obtain ⟨N₀, B, _, _, _, _, hBfin, -, -, hBcmp⟩ := hmodel'
    obtain ⟨e₀, he₀⟩ := hBcmp ℓ lam i
    obtain ⟨eL, -⟩ := heckeModelExtendScalars (k := K) (M := FiniteCompletion K lam.1)
      (tower(i)) KU (B i) e₀ he₀
    have := hBfin i
    exact Module.Finite.equiv eL
  obtain ⟨Sf, hSf⟩ := hfrob hdiv hn hρ s c
  obtain ⟨a, Sb, hSb⟩ := hspec hdiv hn hρ πf hadm hirr hfix s c S₁ hiso
  -- The identity at the chart places.
  have hchart : ∀ (p₀ : ℕ) [Fact p₀.Prime], p₀ ∉ Sf ∪ Sb →
      KottwitzUnramified.IsUnramifiedAt (rationalPrimePlace p₀) F →
      ∀ (c' : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p₀) n)
        (Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p₀))
        (hsplit : (inverseOpposite U.obj).subgroup.map
            (D.rationalInvolution.finiteAdelicPointsSplit p₀
              (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
          (c'.level.comap (D.rationalInvolution.dividingLocalMap p₀
            ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod
            Kaway)
        (πp : SmoothRep.{0, 0, 0} K
          (LocalPoints D.toSecondKindInvolution (rationalPrimePlace p₀)))
        (πaway : Rep.{0} K (D.rationalInvolution.PrimeToPoints p₀)),
        πf.Equiv (Representation.tprod
          (πp.representation.comp
            (D.rationalInvolution.finiteLocalMap (rationalPrimePlace p₀)).toMonoidHom)
          (πaway.ρ.comp ((MonoidHom.snd _ _).comp
            (D.rationalInvolution.finiteAdelicPointsSplit p₀
              (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom))) →
        ∀ (θ : ℂ →+* PadicAlgCl p₀)
          (sq : SqrtPrime (rationalPrimePlace p₀) (AlgebraicClosure K)) (P : Polynomial K),
          IsKottwitzFramePolynomial θ hΦ C.hodgeFunction hconj c' πp sq P →
          ∀ (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
            [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
            (lam : FinitePlacesAbove K ℓ), ℓ ≠ rationalPrimePlace p₀ →
            heckeTraceAt(s, c, vθ, a, P) := by
    intro p₀ _ hp hunr c' Kaway hsplit πp πaway e θ sq P hP ℓ _ _ lam hℓ
    have hadmp : πp.IsAdmissible := isAdmissible_localComponent D U πf hadm hfix hsplit πp
      πaway e
    refine ⟨fun i => hfin ℓ lam i.val, ?_⟩
    let j0 : FiniteCompletion K lam.1 →+* ℂ :=
      (padicAlgClComplexEquiv _).toRingHom.comp (coefficientCompletionEmbedding lam.1)
    refine ⟨j0, 1, fun k hk => ?_⟩
    obtain ⟨T, ⟨B⟩⟩ := htest hn0 p₀ hunr c' θ C.hodgeFunction hconj k hk
    have h1 := hSf p₀ (fun hm => hp (Finset.mem_union_left _ hm)) hunr c' Kaway hsplit θ k hk
      T B ℓ lam hℓ
    have h2 := hSb p₀ (fun hm => hp (Finset.mem_union_right _ hm)) hunr c' Kaway hsplit πp
      πaway ⟨e⟩ B.fj ℓ lam
    have h3 := (hsti p₀ c' θ k T B hunr hk K πp hadmp sq P hP).2
      (j0.comp (algebraMap K (FiniteCompletion K lam.1)))
    have hnlam : (n : FiniteCompletion K lam.1) ≠ 0 := by
      have : CharZero (FiniteCompletion K lam.1) :=
        charZero_of_injective_algebraMap (algebraMap K (FiniteCompletion K lam.1)).injective
      exact Nat.cast_ne_zero.mpr hn0.ne'
    have h12 := mul_left_cancel₀ hnlam (h1.trans h2)
    rw [← h3, RingHom.comp_apply]
    simpa only [map_sum, map_mul, map_pow, map_neg, map_one, map_intCast] using
      congrArg j0 h12
  -- The auxiliary place: a chart place at a prime outside the exceptional sets.
  have hG1 := KottwitzUnramified.kottwitzGoodPrimesCofinite D
  have hG2 := KottwitzUnramified.unramifiedChartHeckeCommutative.{0, 0, 0, 0}
    D.toSecondKindInvolution n
  obtain ⟨S₂, hS₂⟩ := KottwitzUnramified.exists_goodPrimes_factorization D hG1 hG2
    (inverseOpposite U.obj) (AlgebraicClosure K) πf hadm hirr
  refine ⟨a, Sf ∪ Sb, fun ℓ _ _ lam T => ?_,
    fun p₀ _ hp hunr c' hlevel πp hπp θ sq P hP ℓ _ _ lam hℓ => ?_⟩
  · let f : Global.FinitePlace ℚ → ℕ :=
      fun w => ((Rat.HeightOneSpectrum.primesEquiv w : Nat.Primes) : ℕ)
    let X : Finset ℕ := Sf ∪ Sb ∪ S₂ ∪ (insert ℓ T).image f
    obtain ⟨p₀, hp₀X, hp₀⟩ := Nat.exists_infinite_primes (X.sup _root_.id + 1)
    have hpX : p₀ ∉ X := fun hmem => by
      have hle : _root_.id p₀ ≤ X.sup _root_.id := Finset.le_sup hmem
      change p₀ ≤ X.sup _root_.id at hle
      omega
    have : Fact p₀.Prime := ⟨hp₀⟩
    have hpS : p₀ ∉ Sf ∪ Sb := fun hm => hpX (Finset.mem_union_left _
      (Finset.mem_union_left _ hm))
    have hpT : ∀ w ∈ insert ℓ T, w ≠ rationalPrimePlace p₀ := by
      rintro w hw rfl
      exact hpX (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨_, hw, primesEquiv_rationalPrimePlace p₀⟩))
    obtain ⟨hunr, c', ⟨Kaway, hsplit⟩, πp, πaway, ⟨e⟩⟩ :=
      hS₂ p₀ (fun hm => hpX (Finset.mem_union_left _ (Finset.mem_union_right _ hm)))
    let θ : ℂ →+* PadicAlgCl p₀ := (padicAlgClComplexEquiv p₀).symm.toRingHom
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq
      ((KottwitzUnramified.residuePrime (rationalPrimePlace p₀) : ℕ) :
        AlgebraicClosure K) two_pos
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero, eq_comm, Nat.cast_eq_zero] at hz
      exact KottwitzUnramified.residuePrime_ne_zero hz
    let sq : SqrtPrime (rationalPrimePlace p₀) (AlgebraicClosure K) :=
      ⟨Units.mk0 z hz0, hz⟩
    have hadmp : πp.IsAdmissible := isAdmissible_localComponent D U πf hadm hfix hsplit πp
      πaway e
    have hsph := isSphericalIrreducible_of_fixedVectors_ne_bot D U πf hirr hfix p₀ hunr c'
      ⟨Kaway, hsplit⟩ πp ⟨πaway, ⟨e⟩⟩
    obtain ⟨P, hP⟩ := hframe hn0 p₀ c' θ C.hodgeFunction hconj K πp hadmp hsph sq
    have hdeg : 0 < P.natDegree := by
      rw [hP.monic_and_natDegree.2, KottwitzDual.kottwitzDim]
      refine Finset.prod_pos fun τ _ => Nat.choose_pos ?_
      have := KottwitzDual.cmHodge_add hΦ C.hodgeFunction hconj τ
      simp only [KottwitzDual.hodgeDegrees]
      omega
    exact ⟨rationalPrimePlace p₀, harrisPlace p₀ θ (Φ C.distinguished),
      fun hm => hpT _ (Finset.mem_insert_of_mem hm) rfl,
      hpT ℓ (Finset.mem_insert_self ℓ T), P, hP.monic_and_natDegree.1, hdeg,
      hP.eval_zero_ne_zero,
      hchart p₀ hpS hunr c' Kaway hsplit πp πaway e θ sq P hP ℓ lam
        (hpT ℓ (Finset.mem_insert_self ℓ T))⟩
  · obtain ⟨Kaway, hsplit⟩ := hlevel
    obtain ⟨πaway, ⟨e⟩⟩ := hπp
    exact hchart p₀ hp hunr c' Kaway hsplit πp πaway e θ sq P hP ℓ lam hℓ

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
