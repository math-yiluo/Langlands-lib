import Langlands.Representation.Archimedean.RelativeCohomologyLocallyFiniteSum
import Langlands.Representation.Archimedean.RelativeCohomologyRepresentation
import Langlands.Shimura.LevelHeckeHomLocallyFinite

/-! # Relative cohomology of a spectral decomposition, with a commuting group action

Let `V` be a `(𝔤, K)`-module, `𝔤` finite-dimensional, with a commuting action `σV` of a group
`G`, and let `Ψ t : N t ⊗ U t → V` (`t ∈ T`) be injective linear maps intertwining the actions of
`K` and `𝔤` on the `(𝔤, K)`-modules `N t` and the actions of `G` on the representations `U t`
with those on `V`, such that `V` is the internal direct sum of their ranges. For a further
coefficient module `E` and finite-dimensional `X t = H^q(𝔤, K; N t ⊗ E)`, the representation of
`G` on `H^q(𝔤, K; V ⊗ E)` is the direct sum of `dim X t` copies of `U t` over all `t`
(`tensorCohomologyHeckeDecomposition`, with `tensorCohomologyHeckeDecomposition_intertwining`).

* `LocallyFiniteDecomposition.ofLinear`: a linear locally finite decomposition whose inclusions
  intertwine the actions of `K` and `𝔤` is a decomposition of coefficient modules;
* `internalDecomposition`, `tensorBasisDecomposition`: the linear decompositions of `V` into the
  `N t ⊗ U t` and of `N ⊗ U` into copies of `N` along a basis of `U`;
* `spectralDecomposition`: the resulting decomposition of `V` into copies of the `N t`, indexed by
  the pairs of an index `t` and a basis vector of `U t`;
* `evalCohomology`: the map `u ↦ (Ψ t (− ⊗ u) ⊗ 1)_* x` from `U t` to `H^q(𝔤, K; V ⊗ E)` for a
  class `x ∈ H^q(𝔤, K; N t ⊗ E)`;
* `spectralCohomologyBasis`: the basis of `H^q(𝔤, K; V ⊗ E)` made of the
  `evalCohomology t x_b u_c` for bases `(x_b)` of `X t` and `(u_c)` of `U t`.
-/

noncomputable section

open scoped TensorProduct DirectSum

set_option autoImplicit false

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

section OfLinear

variable {K L V : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V}
  {T : Type*} {N : T → Type*} [∀ t, AddCommGroup (N t)] [∀ t, Module ℂ (N t)]
  {ρN : ∀ t, Representation ℂ K (N t)} {πN : ∀ t, L →ₗ⁅ℂ⁆ Module.End ℂ (N t)}

/-- A linear locally finite decomposition whose inclusions intertwine the actions of `K` and of
`𝔤` is a decomposition of coefficient modules: the projections intertwine as well. -/
def LocallyFiniteDecomposition.ofLinear
    (d : Shimura.LevelHecke.LocallyFiniteDecomposition ℂ V N)
    (hK : ∀ t k, d.inclusion t ∘ₗ ρN t k = ρ k ∘ₗ d.inclusion t)
    (hL : ∀ t x, d.inclusion t ∘ₗ πN t x = π x ∘ₗ d.inclusion t) :
    LocallyFiniteDecomposition (T := T) (N := N) ρ π ρN πN where
  inclusion t := ⟨d.inclusion t, mem_coefficientIntertwiners.mpr
    ⟨fun k v => LinearMap.congr_fun (hK t k) v, fun x v => LinearMap.congr_fun (hL t x) v⟩⟩
  projection t := ⟨d.projection t, mem_coefficientIntertwiners.mpr
    ⟨fun k v => LinearMap.congr_fun (d.projection_comp_of_inclusion_comp (ρ k)
        (fun t => ρN t k) (fun t => (hK t k).symm) t) v,
      fun x v => LinearMap.congr_fun (d.projection_comp_of_inclusion_comp (π x)
        (fun t => πN t x) (fun t => (hL t x).symm) t) v⟩⟩
  projection_inclusion := d.projection_inclusion
  projection_inclusion_ne := d.projection_inclusion_ne
  exists_sum := d.exists_sum

end OfLinear

section Linear

/-- The decomposition of `N ⊗ U` into copies of `N` along a basis `b` of `U`: the inclusions are
`n ↦ n ⊗ b c` and the projections `n ⊗ u ↦ b^*_c(u) n`. -/
def tensorBasisDecomposition {N U C : Type*} [AddCommGroup N] [Module ℂ N] [AddCommGroup U]
    [Module ℂ U] (b : Module.Basis C ℂ U) :
    Shimura.LevelHecke.LocallyFiniteDecomposition ℂ (N ⊗[ℂ] U) (fun _ : C => N) :=
  Shimura.LevelHecke.LocallyFiniteDecomposition.ofSpan
    (fun c => (TensorProduct.mk ℂ N U).flip (b c))
    (fun c => (TensorProduct.rid ℂ N).toLinearMap ∘ₗ (b.coord c).lTensor N)
    (by
      intro c
      refine LinearMap.ext fun n => ?_
      simp)
    (by
      intro c c' h
      refine LinearMap.ext fun n => ?_
      simp [Ne.symm h])
    (by
      refine eq_top_iff.mpr ?_
      rw [← TensorProduct.span_tmul_eq_top, Submodule.span_le]
      rintro _ ⟨n, u, rfl⟩
      rw [← b.linearCombination_repr u, Finsupp.linearCombination_apply, Finsupp.sum,
        TensorProduct.tmul_sum]
      refine Submodule.sum_mem _ fun c _ => ?_
      rw [TensorProduct.tmul_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem c ⟨n, rfl⟩))

theorem tensorBasisDecomposition_inclusion {N U C : Type*} [AddCommGroup N] [Module ℂ N]
    [AddCommGroup U] [Module ℂ U] (b : Module.Basis C ℂ U) (c : C) (n : N) :
    (tensorBasisDecomposition (N := N) b).inclusion c n = n ⊗ₜ b c :=
  rfl

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {T : Type*} [DecidableEq T] {N : T → Type*} [∀ t, AddCommGroup (N t)] [∀ t, Module ℂ (N t)]
  {U : T → Type*} [∀ t, AddCommGroup (U t)] [∀ t, Module ℂ (U t)]
  (Ψ : ∀ t, N t ⊗[ℂ] U t →ₗ[ℂ] V)

/-- The decomposition of `V` into the `N t ⊗ U t` given by injective maps `Ψ t` whose ranges
form an internal direct sum. -/
def internalDecomposition (hinj : ∀ t, Function.Injective (Ψ t))
    (hint : DirectSum.IsInternal fun t => LinearMap.range (Ψ t)) :
    Shimura.LevelHecke.LocallyFiniteDecomposition ℂ V (fun t => N t ⊗[ℂ] U t) :=
  Shimura.LevelHecke.LocallyFiniteDecomposition.ofSpan Ψ
    (fun t => (LinearEquiv.ofInjective (Ψ t) (hinj t)).symm.toLinearMap ∘ₗ
      DirectSum.component ℂ T (fun t => LinearMap.range (Ψ t)) t ∘ₗ
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun t => LinearMap.range (Ψ t))
        hint).symm.toLinearMap)
    (by
      intro t
      refine LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
      change (LinearEquiv.ofInjective (Ψ t) (hinj t)).symm
        ((LinearEquiv.ofBijective (DirectSum.coeLinearMap fun t => LinearMap.range (Ψ t))
          hint).symm (Ψ t x) t) = x
      rw [hint.ofBijective_coeLinearMap_of_mem (LinearMap.mem_range_self (Ψ t) x),
        LinearEquiv.symm_apply_eq]
      exact Subtype.ext (LinearEquiv.ofInjective_apply _ _).symm)
    (by
      intro s t hst
      refine LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.zero_apply]
      change (LinearEquiv.ofInjective (Ψ s) (hinj s)).symm
        ((LinearEquiv.ofBijective (DirectSum.coeLinearMap fun t => LinearMap.range (Ψ t))
          hint).symm (Ψ t x) s) = 0
      rw [hint.ofBijective_coeLinearMap_of_mem_ne (Ne.symm hst)
        (LinearMap.mem_range_self (Ψ t) x), map_zero])
    hint.submodule_iSup_eq_top

theorem internalDecomposition_inclusion (hinj : ∀ t, Function.Injective (Ψ t))
    (hint : DirectSum.IsInternal fun t => LinearMap.range (Ψ t)) (t : T) :
    (internalDecomposition Ψ hinj hint).inclusion t = Ψ t :=
  rfl

end Linear

section Spectral

variable {K L V : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  (P : HarishChandraPair K L)
  {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V}
  {T : Type*} [DecidableEq T] {N : T → Type*} [∀ t, AddCommGroup (N t)] [∀ t, Module ℂ (N t)]
  {ρN : ∀ t, Representation ℂ K (N t)} {πN : ∀ t, L →ₗ⁅ℂ⁆ Module.End ℂ (N t)}
  {U : T → Type*} [∀ t, AddCommGroup (U t)] [∀ t, Module ℂ (U t)]
  {Ψ : ∀ t, N t ⊗[ℂ] U t →ₗ[ℂ] V}
  (hinj : ∀ t, Function.Injective (Ψ t))
  (hint : DirectSum.IsInternal fun t => LinearMap.range (Ψ t))
  (hΨK : ∀ t k, Ψ t ∘ₗ (ρN t k).rTensor (U t) = ρ k ∘ₗ Ψ t)
  (hΨL : ∀ t x, Ψ t ∘ₗ (πN t x).rTensor (U t) = π x ∘ₗ Ψ t)

include hΨK hΨL in
/-- The decomposition of `V` into copies of the `N t`, indexed by the pairs `⟨t, c⟩` of an index
and a basis vector `u_c` of `U t`; the inclusion of `⟨t, c⟩` is `n ↦ Ψ t (n ⊗ u_c)`. -/
def spectralDecomposition :
    LocallyFiniteDecomposition (T := Σ t, Module.Free.ChooseBasisIndex ℂ (U t))
      (N := fun p => N p.1) ρ π (fun p => ρN p.1) (fun p => πN p.1) :=
  LocallyFiniteDecomposition.ofLinear
    ((internalDecomposition Ψ hinj hint).sigma
      fun t => tensorBasisDecomposition (N := N t) (Module.Free.chooseBasis ℂ (U t)))
    (by
      rintro ⟨t, c⟩ k
      refine LinearMap.ext fun n => ?_
      exact LinearMap.congr_fun (hΨK t k) (n ⊗ₜ Module.Free.chooseBasis ℂ (U t) c))
    (by
      rintro ⟨t, c⟩ x
      refine LinearMap.ext fun n => ?_
      exact LinearMap.congr_fun (hΨL t x) (n ⊗ₜ Module.Free.chooseBasis ℂ (U t) c))

theorem spectralDecomposition_inclusion_apply (p : Σ t, Module.Free.ChooseBasisIndex ℂ (U t))
    (n : N p.1) :
    ((spectralDecomposition hinj hint hΨK hΨL).inclusion p).1 n =
      Ψ p.1 (n ⊗ₜ Module.Free.chooseBasis ℂ (U p.1) p.2) :=
  rfl

/-- The coefficient intertwiner `n ↦ Ψ t (n ⊗ u)`, linear in `u`. -/
def evalIntertwiner (t : T) : U t →ₗ[ℂ] coefficientIntertwiners (ρN t) (πN t) ρ π :=
  ((LinearMap.llcomp ℂ (N t) (N t ⊗[ℂ] U t) V (Ψ t)) ∘ₗ
    (TensorProduct.mk ℂ (N t) (U t)).flip).codRestrict _ fun u =>
    mem_coefficientIntertwiners.mpr
      ⟨fun k n => LinearMap.congr_fun (hΨK t k) (n ⊗ₜ u),
        fun x n => LinearMap.congr_fun (hΨL t x) (n ⊗ₜ u)⟩

omit [DecidableEq T] in
theorem evalIntertwiner_apply (t : T) (u : U t) (n : N t) :
    (evalIntertwiner hΨK hΨL t u).1 n = Ψ t (n ⊗ₜ u) :=
  rfl

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  (ξK : Representation ℂ K E) (ξL : L →ₗ⁅ℂ⁆ Module.End ℂ E)

/-- The map `u ↦ (Ψ t (− ⊗ u) ⊗ 1)_* x` from `U t` to `H^q(𝔤, K; V ⊗ E)` for a class
`x ∈ H^q(𝔤, K; N t ⊗ E)`. -/
def evalCohomology (q : ℕ) (t : T) (x : P.tensorCohomology (ρN t) (πN t) ξK ξL q) :
    U t →ₗ[ℂ] P.tensorCohomology ρ π ξK ξL q :=
  LinearMap.applyₗ x ∘ₗ P.cohomologyMapLinear q ∘ₗ
    tensorRightCoefficientIntertwiners ξK ξL ∘ₗ evalIntertwiner hΨK hΨL t

omit [DecidableEq T] in
theorem evalCohomology_apply (q : ℕ) (t : T) (x : P.tensorCohomology (ρN t) (πN t) ξK ξL q)
    (u : U t) :
    evalCohomology P hΨK hΨL ξK ξL q t x u =
      P.cohomologyMap (tensorRightCoefficientIntertwiners ξK ξL (evalIntertwiner hΨK hΨL t u)) q
        x :=
  rfl

/-- The basis `DFinsupp.basis b` of `Π₀ i, M i` built from bases `b i` of the summands sends
`⟨i, j⟩` to `single i (b i j)`. -/
theorem dfinsuppBasis_apply {ι : Type*} [DecidableEq ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module ℂ (M i)] {η : ι → Type*}
    (b : ∀ i, Module.Basis (η i) ℂ (M i)) (i : ι) (j : η i) :
    DFinsupp.basis b ⟨i, j⟩ = DFinsupp.single i (b i j) := by
  simp [DFinsupp.basis]

theorem spectralDecomposition_inclusion (p : Σ t, Module.Free.ChooseBasisIndex ℂ (U t)) :
    (spectralDecomposition hinj hint hΨK hΨL).inclusion p =
      evalIntertwiner hΨK hΨL p.1 (Module.Free.chooseBasis ℂ (U p.1) p.2) :=
  Subtype.ext (LinearMap.ext fun _ => rfl)

variable (q : ℕ) [Module.Finite ℂ L]
  [∀ t, FiniteDimensional ℂ (P.tensorCohomology (ρN t) (πN t) ξK ξL q)]

open Classical

omit [DecidableEq T] in
/-- The regrouping `⟨⟨t, c⟩, b⟩ ↦ ⟨⟨t, b⟩, c⟩` of iterated dependent pairs. -/
def sigmaSigmaSwap {A B : T → Type*} : (Σ p : Σ t, A t, B p.1) ≃ Σ s : Σ t, B t, A s.1 where
  toFun x := ⟨⟨x.1.1, x.2⟩, x.1.2⟩
  invFun s := ⟨⟨s.1.1, s.2⟩, s.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The basis of `H^q(𝔤, K; V ⊗ E)` made of the classes `(Ψ t (− ⊗ u_c) ⊗ 1)_* x_b`, for an
index `t`, a basis vector `u_c` of `U t` and a basis vector `x_b` of `H^q(𝔤, K; N t ⊗ E)`. -/
def spectralCohomologyBasis :
    Module.Basis (Σ p : Σ t, Module.Free.ChooseBasisIndex ℂ (U t),
        Fin (Module.finrank ℂ (P.tensorCohomology (ρN p.1) (πN p.1) ξK ξL q))) ℂ
      (P.tensorCohomology ρ π ξK ξL q) :=
  (DFinsupp.basis fun p : Σ t, Module.Free.ChooseBasisIndex ℂ (U t) =>
      Module.finBasis ℂ (P.tensorCohomology (ρN p.1) (πN p.1) ξK ξL q)).map
    ((spectralDecomposition hinj hint hΨK hΨL).tensorCohomologyEquivDirectSum P ξK ξL q)

theorem spectralCohomologyBasis_apply (p : Σ t, Module.Free.ChooseBasisIndex ℂ (U t))
    (b : Fin (Module.finrank ℂ (P.tensorCohomology (ρN p.1) (πN p.1) ξK ξL q))) :
    spectralCohomologyBasis P hinj hint hΨK hΨL ξK ξL q ⟨p, b⟩ =
      evalCohomology P hΨK hΨL ξK ξL q p.1
        (Module.finBasis ℂ (P.tensorCohomology (ρN p.1) (πN p.1) ξK ξL q) b)
        (Module.Free.chooseBasis ℂ (U p.1) p.2) := by
  rw [spectralCohomologyBasis, Module.Basis.map_apply]
  have h := dfinsuppBasis_apply
    (η := fun p : Σ t, Module.Free.ChooseBasisIndex ℂ (U t) =>
      Fin (Module.finrank ℂ (P.tensorCohomology (ρN p.1) (πN p.1) ξK ξL q)))
    (fun p : Σ t, Module.Free.ChooseBasisIndex ℂ (U t) =>
      Module.finBasis ℂ (P.tensorCohomology (ρN p.1) (πN p.1) ξK ξL q)) p b
  rw [h]
  refine ((spectralDecomposition hinj hint hΨK hΨL).tensorCohomologyEquivDirectSum_lof
    ξK ξL q p _).trans ?_
  rw [spectralDecomposition_inclusion, evalCohomology_apply]

/-- **The representation `H^q(𝔤, K; V ⊗ E)` as a sum of copies of the `U t`.** The summand of
index `⟨t, b⟩` is the image of `u ↦ (Ψ t (− ⊗ u) ⊗ 1)_* x_b` for the `b`-th basis vector `x_b` of
the finite-dimensional space `H^q(𝔤, K; N t ⊗ E)`. -/
def tensorCohomologyHeckeDecomposition :
    Shimura.LevelHecke.LocallyFiniteDecomposition ℂ (P.tensorCohomology ρ π ξK ξL q)
      (fun s : Σ t, Fin (Module.finrank ℂ (P.tensorCohomology (ρN t) (πN t) ξK ξL q)) =>
        U s.1) :=
  Shimura.LevelHecke.LocallyFiniteDecomposition.ofBasis
    (spectralCohomologyBasis P hinj hint hΨK hΨL ξK ξL q)
    (I := fun s => Module.Free.ChooseBasisIndex ℂ (U s.1))
    (sigmaSigmaSwap (A := fun t => Module.Free.ChooseBasisIndex ℂ (U t))
      (B := fun t => Fin (Module.finrank ℂ (P.tensorCohomology (ρN t) (πN t) ξK ξL q))))
    (fun s => Module.Free.chooseBasis ℂ (U s.1))

/-- The inclusion of the summand `⟨t, b⟩` of `tensorCohomologyHeckeDecomposition` is
`u ↦ (Ψ t (− ⊗ u) ⊗ 1)_* x_b`. -/
theorem tensorCohomologyHeckeDecomposition_inclusion
    (s : Σ t, Fin (Module.finrank ℂ (P.tensorCohomology (ρN t) (πN t) ξK ξL q))) :
    (tensorCohomologyHeckeDecomposition P hinj hint hΨK hΨL ξK ξL q).inclusion s =
      evalCohomology P hΨK hΨL ξK ξL q s.1
        (Module.finBasis ℂ (P.tensorCohomology (ρN s.1) (πN s.1) ξK ξL q) s.2) := by
  refine (Module.Free.chooseBasis ℂ (U s.1)).ext fun c => ?_
  have h1 := Shimura.LevelHecke.LocallyFiniteDecomposition.ofBasis_inclusion_basis
    (spectralCohomologyBasis P hinj hint hΨK hΨL ξK ξL q)
    (I := fun s => Module.Free.ChooseBasisIndex ℂ (U s.1))
    (sigmaSigmaSwap (A := fun t => Module.Free.ChooseBasisIndex ℂ (U t))
      (B := fun t => Fin (Module.finrank ℂ (P.tensorCohomology (ρN t) (πN t) ξK ξL q))))
    (fun s => Module.Free.chooseBasis ℂ (U s.1)) s c
  have h2 := spectralCohomologyBasis_apply P hinj hint hΨK hΨL ξK ξL q ⟨s.1, c⟩ s.2
  exact h1.trans h2

/-- If a group `G` acts on `V` commuting with `K` and `𝔤`, and on the `U t`, and the maps `Ψ t`
intertwine `1 ⊗ σU t` with `σV`, then the inclusions of `tensorCohomologyHeckeDecomposition`
intertwine `σU t` with the induced action of `G` on `H^q(𝔤, K; V ⊗ E)`. -/
theorem tensorCohomologyHeckeDecomposition_intertwining {G : Type*} [Monoid G]
    (σV : Representation ℂ G V) (hK : ∀ g k, σV g * ρ k = ρ k * σV g)
    (hL : ∀ g x, σV g * π x = π x * σV g) (σU : ∀ t, Representation ℂ G (U t))
    (hΨG : ∀ t g, Ψ t ∘ₗ (σU t g).lTensor (N t) = σV g ∘ₗ Ψ t)
    (s : Σ t, Fin (Module.finrank ℂ (P.tensorCohomology (ρN t) (πN t) ξK ξL q))) (g : G) :
    (tensorCohomologyHeckeDecomposition P hinj hint hΨK hΨL ξK ξL q).inclusion s ∘ₗ σU s.1 g =
      tensorCohomologyRepresentation P ρ π σV hK hL ξK ξL q g ∘ₗ
        (tensorCohomologyHeckeDecomposition P hinj hint hΨK hΨL ξK ξL q).inclusion s := by
  rw [tensorCohomologyHeckeDecomposition_inclusion]
  refine LinearMap.ext fun u => ?_
  change P.cohomologyMap (tensorRightCoefficientIntertwiners ξK ξL
      (evalIntertwiner hΨK hΨL s.1 (σU s.1 g u))) q _ =
    (P.cohomologyMap (tensorRightCoefficientIntertwiners ξK ξL
      (commutingCoefficientIntertwiner ρ π σV hK hL g)) q).comp
    (P.cohomologyMap (tensorRightCoefficientIntertwiners ξK ξL
      (evalIntertwiner hΨK hΨL s.1 u)) q) _
  refine Eq.trans (congrArg (fun F => P.cohomologyMap F q
      (Module.finBasis ℂ (P.tensorCohomology (ρN s.1) (πN s.1) ξK ξL q) s.2)) ?_)
    (LinearMap.congr_fun (cohomologyMap_comp P
      (tensorRightCoefficientIntertwiners ξK ξL (evalIntertwiner hΨK hΨL s.1 u))
      (tensorRightCoefficientIntertwiners ξK ξL
        (commutingCoefficientIntertwiner ρ π σV hK hL g)) q) _)
  refine Subtype.ext (TensorProduct.ext' fun n e => ?_)
  change Ψ s.1 (n ⊗ₜ σU s.1 g u) ⊗ₜ e = σV g (Ψ s.1 (n ⊗ₜ u)) ⊗ₜ e
  exact congrArg (· ⊗ₜ[ℂ] e) (LinearMap.congr_fun (hΨG s.1 g) (n ⊗ₜ u))

end Spectral

end Langlands.Archimedean.HarishChandraPair
