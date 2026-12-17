import Langlands.Ngo.PrincipalToralInvariantsProof

/-! # Affine lines in the Lie algebra and density of their parameters

The affine line over a field `k` is the spectrum of the polynomial algebra
`k[X]`. A pair of Lie algebra vectors `t` and `v` defines the morphism
`family t v` from the affine line to the Lie algebra scheme whose value at a
scalar `c` is `t + c • v` (`parameter_family`). Over an infinite field every
nonempty open of the affine line contains a rational point avoiding any
prescribed finite set of scalars (`dense`). -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj Polynomial

namespace Langlands.Ngo.LieLine

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable (k : Type u) [Field k]

/-- The affine line over `k`, as the spectrum of the polynomial algebra `k[X]`
over `Spec k`. -/
abbrev lineBase := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k[X]))

/-- The structure morphism of the affine line is smooth. -/
theorem smooth_lineBase : Smooth (lineBase k).hom := by
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).2
    (RingHom.smooth_algebraMap.2 (show Algebra.Smooth k k[X] from {}))

variable {k}

/-- The rational point of the affine line at the scalar `c`, induced by
evaluation of polynomials at `c`. -/
def parameter (c : k) : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) ⟶
    lineBase k :=
  (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (Polynomial.aeval c : k[X] →ₐ[k] k)).op

/-- Over an infinite field, a nonempty open of the affine line contains the
rational point at some scalar `c` satisfying a property that holds for all but
finitely many scalars. -/
theorem dense [Infinite k] {P : k → Prop} (hP : ∀ᶠ c in cofinite, P c)
    (U : (lineBase k).left.Opens) (hU : (U : Set (lineBase k).left).Nonempty) :
    ∃ c : k, (parameter c).left (IsLocalRing.closedPoint k) ∈ U ∧ P c := by
  obtain ⟨p, hp⟩ := hU
  let V : TopologicalSpace.Opens (PrimeSpectrum k[X]) := U
  change p ∈ (V : Set (PrimeSpectrum k[X])) at hp
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hpf, hfU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hp V.isOpen
  have hf : f ≠ 0 := fun h => (PrimeSpectrum.mem_basicOpen _ _).mp hpf
    (h ▸ Ideal.zero_mem _)
  obtain ⟨c, hc, hPc⟩ := ((Polynomial.eventually_eval_ne_zero_cofinite hf).and hP).exists
  refine ⟨c, hfU ?_, hPc⟩
  apply (PrimeSpectrum.mem_basicOpen _ _).mpr
  change Polynomial.aeval c f ∉ IsLocalRing.maximalIdeal k
  simpa only [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, Polynomial.coe_aeval_eq_eval] using hc

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

/-- The affine line `c ↦ t + c • v` in the Lie algebra scheme, induced by the
algebra map `PrincipalToralInvariants.line t v`. -/
def family (t v : Additive (lieKernel G k)) : lineBase k ⟶ Lie.vectorScheme G :=
  (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (PrincipalToralInvariants.line t v)).op

/-- The value of `family t v` at the scalar `c` is the point `t + c • v`. -/
theorem parameter_family (t v : Additive (lieKernel G k)) (c : k) :
    parameter c ≫ family t v = Lie.vectorPoints G k (t + c • v) := by
  rw [parameter, family, ← Functor.map_comp, Lie.vectorPoints_apply,
    ← PrincipalToralInvariants.eval_line]
  rfl

end Langlands.Ngo.LieLine
