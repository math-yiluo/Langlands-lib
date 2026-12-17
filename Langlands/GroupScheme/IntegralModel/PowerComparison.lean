import Langlands.GroupScheme.IntegralModel.LieLatticeReduction
import Langlands.GroupScheme.Lie.SurjectiveDifferentialProof
import Langlands.GroupScheme.Lie.ZeroTangentTriviality
import Langlands.GroupScheme.FiniteTypeIdentityComponent
import Langlands.GroupScheme.FiniteFibreQuasiFiniteNeighbourhood
import Langlands.GroupScheme.CentralIsogeny.FiniteKernelQuotient
import Langlands.GroupScheme.Torus.Lattice

/-! # Isogenies of special fibres from power identities on generic fibres -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

namespace Lie

variable {k : Type u} [Field k] {G H : GroupScheme (Spec (.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- An injective differential forces the identity component of the kernel to
be trivial. Its open immersion then gives a quasi-finite chart at the unit. -/
theorem isFinite_kernel_of_injective_differential [LocallyOfFiniteType G.X.hom]
    (q : G ⟶ H) (hi : Function.Injective (targetMapLinear q k)) : IsFinite (kernel q).X.hom := by
  have : IsClosedImmersion (kernelι q).hom.hom.left := inferInstance
  have : IsAffineHom (kernel q).X.hom := by
    rw [← Over.w (kernelι q).hom.hom]
    infer_instance
  have : LocallyOfFiniteType (kernel q).X.hom := by
    rw [← Over.w (kernelι q).hom.hom]
    infer_instance
  let C := finiteTypeIdentityComponent (kernel q)
  let i := finiteTypeIdentityComponentι (kernel q)
  let j := i ≫ kernelι q
  have : Mono j.hom.hom := by
    change Mono (i.hom.hom ≫ (kernelι q).hom.hom)
    have : Mono i.hom.hom := Over.mono_of_mono_left _
    infer_instance
  have hzero (x : Additive (lieKernel C k)) :
      targetMapLinear q k (targetMapLinear j k x) = 0 := by
    apply Additive.toMul.injective
    apply Subtype.ext
    change (x.toMul.val ≫ i.hom.hom ≫ (kernelι q).hom.hom) ≫ q.hom.hom = 1
    rw [← Category.assoc x.toMul.val]
    exact (kernelPointsEquiv q _ (x.toMul.val ≫ i.hom.hom)).property
  have : Subsingleton (lieKernel C k) := ⟨fun x y => Additive.ofMul.injective
    (targetMapLinear_injective j k (hi
      ((hzero (Additive.ofMul x)).trans (hzero (Additive.ofMul y)).symm)))⟩
  have : IsIso C.X.hom := isIso_structure_of_subsingleton_lieKernel C
  exact FiniteFibreQuasiFiniteNeighbourhood.isFinite_of_open_chart (kernel q)
    i.hom.hom η[C.X] (MonObj.one_comp _)

/-- A bijective differential gives an isogeny for smooth affine groups with
connected target. -/
theorem isIsogeny_of_bijective_differential [Smooth G.X.hom] [Smooth H.X.hom]
    [ConnectedSpace H.X.left] (q : G ⟶ H) (h : Function.Bijective (targetMapLinear q k)) :
    IsIsogeny q := by
  obtain ⟨hsm, hs⟩ := smoothSurjectiveOfSurjectiveDifferential k G H inferInstance inferInstance
    inferInstance inferInstance inferInstance q h.2
  have : QuasiCompact q.hom.hom.left := by
    have : QuasiCompact (q.hom.hom.left ≫ H.X.hom) := by rw [Over.w]; infer_instance
    exact QuasiCompact.of_comp q.hom.hom.left H.X.hom
  have := isFinite_kernel_of_injective_differential q h.1
  exact ⟨isFinite_of_finite_kernel q, inferInstance, hs⟩

end Lie

namespace IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [Field K]
  [Algebra R K] [IsFractionRing R K]
  {G H : CommGroupScheme (Spec (.of K))}
  (M : IntegralModel R K G.toGrp) (N : IntegralModel R K H.toGrp)

/-- Integral extensions of two generic maps with both composites equal to
a power of order invertible in the residue field. -/
structure PowerComparison (p : G ⟶ H) where
  q : H ⟶ G
  n : ℕ
  unit : (n : IsLocalRing.ResidueField R) ≠ 0
  pq : p ≫ q = n • 𝟙 G
  qp : q ≫ p = n • 𝟙 H
  forward : M.Hom N (CommGroupScheme.groupHom p)
  backward : N.Hom M (CommGroupScheme.groupHom q)

namespace PowerComparison

variable {M N} {p : G ⟶ H}

/-- Evaluate the generic power relation on any test scheme. -/
theorem comp_pow {q : H ⟶ G} {n : ℕ} (h : p ≫ q = n • 𝟙 G)
    {T : Over (Spec (.of K))} (x : T ⟶ G.X) :
    (x ≫ (CommGroupScheme.groupHom p).hom.hom) ≫ (CommGroupScheme.groupHom q).hom.hom = x ^ n := by
  rw [← comp_groupHom_comp, h]
  have he : x ≫ (CommGroupScheme.groupHom (n • 𝟙 G)).hom.hom =
      (x ≫ (CommGroupScheme.groupHom (𝟙 G)).hom.hom) ^ n :=
    congrArg Additive.toMul (map_nsmul (evalHom G.toGrp G.toGrp T x) n (𝟙 G))
  rw [he]
  exact congrArg (fun y : T ⟶ G.X => y ^ n) (Category.comp_id x)

local notation "κ" => IsLocalRing.ResidueField R

omit [IsDomain R] [IsLocalRing R] [IsFractionRing R K] in
private theorem generic_comp [IsAffineHom G.toGrp.X.hom] [IsAffineHom H.toGrp.X.hom]
    {q : H ⟶ G} {n : ℕ} (h : p ≫ q = n • 𝟙 G)
    (X : GenericLie R G.toGrp) :
    GenericLie.map R (CommGroupScheme.groupHom q)
      (GenericLie.map R (CommGroupScheme.groupHom p) X) = n • X := by
  apply (GenericLie.equiv R G.toGrp).injective
  apply Additive.toMul.injective
  apply Subtype.ext
  exact comp_pow h ((GenericLie.equiv R G.toGrp X).toMul.val)

/-- Compositions of the special fibre differentials are scalar multiplication.
Only the generic composition and smoothness of the starting model are used. -/
theorem special_comp {q : H ⟶ G} {n : ℕ} (h : p ≫ q = n • 𝟙 G)
    (a : M.Hom N (CommGroupScheme.groupHom p)) (b : N.Hom M (CommGroupScheme.groupHom q))
    (hM : M.IsSmooth) (X : Additive (lieKernel M.specialFibre κ)) :
    Lie.targetMapLinear b.specialFibreMap κ (Lie.targetMapLinear a.specialFibreMap κ X) =
      (n : κ) • X := by
  have := M.generic_isAffineHom
  have := N.generic_isAffineHom
  have h₁ (Y : M.LieModule) :
      Lie.targetMapLinear b.hom (CommRingCat.of R)
        (Lie.targetMapLinear a.hom (CommRingCat.of R) Y) = n • Y := by
    apply M.lieMap_injective
    rw [b.lieMap_naturality, a.lieMap_naturality, generic_comp h, map_nsmul]
  have h₂ (Z : GenericLie R M.specialFibre) :
      GenericLie.map R b.specialFibreMap (GenericLie.map R a.specialFibreMap Z) = n • Z := by
    obtain ⟨Y, rfl⟩ := M.lieReduction_surjective hM Z
    rw [← a.lieReduction_naturality, ← b.lieReduction_naturality, h₁, map_nsmul]
  rw [Nat.cast_smul_eq_nsmul]
  exact h₂ ((GenericLie.equiv R M.specialFibre).symm X)

variable (c : PowerComparison M N p)

/-- The special fibre differential is a linear isomorphism. -/
theorem bijective (hM : M.IsSmooth) (hN : N.IsSmooth) :
    Function.Bijective (Lie.targetMapLinear c.forward.specialFibreMap κ) := by
  constructor
  · intro x y he
    have heq := congrArg (Lie.targetMapLinear c.backward.specialFibreMap κ) he
    rw [special_comp c.pq c.forward c.backward hM, special_comp c.pq c.forward c.backward hM] at heq
    exact (inv_smul_smul₀ c.unit x).symm.trans ((congrArg (fun z => (c.n : κ)⁻¹ • z) heq).trans
      (inv_smul_smul₀ c.unit y))
  · intro y
    exact ⟨Lie.targetMapLinear c.backward.specialFibreMap κ ((c.n : κ)⁻¹ • y),
      (special_comp c.qp c.backward c.forward hN _).trans (smul_inv_smul₀ c.unit y)⟩

/-- Specialization preserves the isogeny under the prime-to-characteristic
power hypotheses and connectedness of the target special fibre. -/
theorem special_isIsogeny (hM : M.IsSmooth) (hN : N.IsSmooth)
    [ConnectedSpace N.specialFibre.X.left] : IsIsogeny c.forward.specialFibreMap := by
  have : Smooth M.group.X.hom := hM
  have : Smooth N.group.X.hom := hN
  have : Smooth M.specialFibre.X.hom :=
    inferInstanceAs (Smooth (pullback.snd M.group.X.hom (residueBaseMap R)))
  have : Smooth N.specialFibre.X.hom :=
    inferInstanceAs (Smooth (pullback.snd N.group.X.hom (residueBaseMap R)))
  exact Lie.isIsogeny_of_bijective_differential _ (c.bijective hM hN)

end PowerComparison
end IntegralModel
end Langlands.GroupScheme
