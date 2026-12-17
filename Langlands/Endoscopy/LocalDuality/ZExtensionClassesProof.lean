import Langlands.Endoscopy.LocalDuality.ZExtensionClasses
import Langlands.Geometry.Building.Kottwitz.CentralTorusExactnessProof
import Langlands.Geometry.Building.Kottwitz.CentralTorusInertiaInjectivityProof

/-! # Injectivity on torsion coinvariants for a z-extension -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup Representation
open Langlands.Geometry.Building.Kottwitz

universe u

/-- In a short exact sequence with permutation kernel and finite action on the
middle term, the projection is injective on torsion in the coinvariants. -/
private theorem torsionMap_injective_of_permutation_kernel
    {Γ A B C I : Type*} [Group Γ] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {ρ : Representation ℤ Γ A} {τ : Representation ℤ Γ B} {υ : Representation ℤ Γ C}
    (i : IntertwiningMap ρ τ) (p : IntertwiningMap τ υ)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (he : LinearMap.range i.toLinearMap = LinearMap.ker p.toLinearMap)
    (b : Module.Basis I ℤ A) (hb : ∀ (g : Γ) (j : I), ∃ k, ρ g (b j) = b k)
    (hfin : (Set.range τ).Finite) : Function.Injective (torsionMap p) := by
  have htf : ∀ (n : ℕ) (x : Coinvariants ρ), n ≠ 0 → n • x = 0 → x = 0 :=
    fun _ _ hn hx => CoinvariantsNorm.eq_zero_of_smul_eq_zero_of_permuted ρ b hb hn hx
  have hinj : Function.Injective (Coinvariants.map ρ τ i) :=
    CoinvariantsNorm.injective_of_finite_range ρ τ i.toLinearMap hi i.isIntertwining
      hfin htf _ (Coinvariants.map_mk i)
  have hker := (Coinvariants.rightExact_of_descent i.toLinearMap p.toLinearMap
    p.isIntertwining (Coinvariants.map ρ τ i) (Coinvariants.map_mk i)
    (Coinvariants.map τ υ p) (Coinvariants.map_mk p) hp he.symm).2
  rw [injective_iff_map_eq_one]
  intro x hx
  have hx' : x.toAdd.val ∈ LinearMap.ker (Coinvariants.map τ υ p) :=
    LinearMap.mem_ker.mpr (congrArg (fun y => y.toAdd.val) hx)
  rw [hker] at hx'
  obtain ⟨a, ha⟩ := hx'
  obtain ⟨n, hn⟩ := x.toAdd.property
  change (n.val : ℤ) • x.toAdd.val = 0 at hn
  have hna : n.val.natAbs • a = 0 := by
    apply hinj
    rw [map_nsmul, ha, map_zero]
    exact natAbs_nsmul_eq_zero.mpr hn
  have ha0 := htf _ a (Int.natAbs_pos.mpr (nonZeroDivisors.coe_ne_zero n)).ne' hna
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  change x.toAdd.val = 0
  rw [← ha, ha0, map_zero]

/-- The equivariant map used by `reductiveClassesMap`, before passing to coinvariants. -/
private def equivariantFundamentalMap (F K : Type u) [Field F] [Field K] [Algebra F K]
    [IsSepClosure F K] {G H : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (hH : IsConnectedReductive H) (f : G ⟶ H) :
    IntertwiningMap (fundamentalGroupGalois F G K hG) (fundamentalGroupGalois F H K hH) where
  toLinearMap := fundamentalGroupMap F K G H hG hH f
  isIntertwining' σ := LinearMap.ext <| (algebraicFundamentalGroupMap F K G H hG hH
    (chosenChoice F G hG) (chosenChoice F H hH) f).2.2.1 σ

/-- Projection along a z-extension is injective on torsion coinvariants. -/
theorem zExtensionClasses : ZExtensionClassesStatement.{u} := by
  intro _ F K _ _ _ _ G z
  obtain ⟨hi, hp, he⟩ := centralTorusFundamentalExactness.zExtension F K z
  obtain ⟨I, b, hb⟩ := IsInducedTorus.exists_permuted_fundamentalGroup_basis F K z.Z
    z.isZExtension.induced
  exact torsionMap_injective_of_permutation_kernel
    (equivariantFundamentalMap F K
      z.isZExtension.induced.isTorus.isConnectedReductive_of_fieldSplitting
      z.isZExtension.source_reductive z.i)
    (equivariantFundamentalMap F K z.isZExtension.source_reductive
      z.isZExtension.target_reductive z.p)
    hi hp he b hb (fundamentalGroupGalois_finite_range F K z.H z.isZExtension.source_reductive)

end Langlands.Endoscopy.LocalDuality
