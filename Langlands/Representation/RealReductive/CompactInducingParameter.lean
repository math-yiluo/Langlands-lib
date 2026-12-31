import Langlands.Representation.RealReductive.CompactInducingCartan
import Langlands.Representation.RealReductive.DiagonalPrincipalTest
import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.InductionNontrivial
import Langlands.Representation.RealReductive.InductionCartanUnitarity
import Langlands.Representation.RealReductive.VoganStagedInduction

/-! # Infinitesimal covariance for compact evaluation -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.ParabolicPair
open Langlands.Archimedean.HarishChandraPair Langlands.Algebra.HarishChandra
open VoganLieResolution UniversalEnvelopingAlgebra
open Langlands.Algebra.LieCentralRadical (baseChangeHom)
open scoped TensorProduct
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {P : ParabolicPair R} {δ : P.zeroLeviSubgroup →* ℂˣ}
  {hp : P.IsMinimal} {W : ModuleRep.{v,u,w} R.harishChandraPair}
local notation "j" => P.zeroLeviLieMap Langlands.RealReductive.zeroLeviLieAlgebra

private theorem central_tmul (hm : IsLieAbelian P.zeroLevi.lieAlgebra)
    (t : P.zeroLevi.lieAlgebra) (y : P.zeroLevi.complexLieAlgebra) :
    ⁅(1 : ℂ) ⊗ₜ[ℝ] t,y⁆ = 0 := by
  induction y using TensorProduct.inductionOn with
  | add a b ha hb =>
    exact (lie_add ((1 : ℂ) ⊗ₜ[ℝ] t : P.zeroLevi.complexLieAlgebra) a b).trans
      ((congrArg₂ (· + ·) ha hb).trans (zero_add _))
  | tmul w y => rw [LieAlgebra.ExtendScalars.bracket_tmul,hm.trivial,TensorProduct.tmul_zero]

/-- Differential of the inducing character on a compact Cartan generator, read
from its Harish-Chandra parameter when the zero Levi Lie algebra is abelian. -/
theorem hasDerivAt_character_of_parameter (hδ : Continuous δ)
    (hm : IsLieAbelian P.zeroLevi.lieAlgebra) {T : LieSubalgebra ℝ P.zeroLevi.lieAlgebra}
    {Λ : Module.Dual ℂ (baseChangeHom (K := ℂ) T.incl).range}
    {χ : P.zeroLevi.envelopingCenter →ₐ[ℂ] ℂ}
    (hT : IsSplitCartan (baseChangeHom (K := ℂ) T.incl).range)
    (hΛ : IsHarishChandraParameter _ Λ χ)
    (hχ : HasInfinitesimalCharacterOnHarishChandraModule P.zeroLevi
      (HilbertRepresentation.ofCharacter δ hδ).toFrechet χ)
    [hn : Nontrivial (harishChandraSpace P.zeroLevi (HilbertRepresentation.ofCharacter δ hδ).toFrechet)]
    (t : T) (ht : t.val ∈ P.zeroLevi.realKAlgebra) :
    HasDerivAt (fun s : ℝ => (δ (P.zeroLevi.exp (s • t.val)) : ℂ))
      (Λ ((baseChangeHom (K := ℂ) T.incl).rangeRestrict (1 ⊗ₜ[ℝ] t))) 0 := by
  let σ := HilbertRepresentation.ofCharacter δ hδ
  let V := harishChandraSpace P.zeroLevi σ.toFrechet
  obtain ⟨ρ,d,hc,hs⟩ := hχ
  let x := (baseChangeHom (K := ℂ) T.incl).rangeRestrict (1 ⊗ₜ[ℝ] t)
  let z : P.zeroLevi.envelopingCenter := centralGenerator x.val (central_tmul hm t.val)
  rw [parameter_centralGenerator hT hΛ x (central_tmul hm t.val)]
  have : Nontrivial V := hn
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  let a : ℂ := v.val
  have hv' : a ≠ 0 := fun h => hv (Subtype.ext h)
  let u : V := a⁻¹ • v
  have hu : (show ℂ from u.val) = 1 := inv_mul_cancel₀ hv'
  have hz := DFunLike.congr_fun (hs z) u
  rw [Module.algebraMap_end_apply] at hz
  change lift ℂ d (ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] t.val)) u = χ z • u at hz
  rw [lift_ι_apply] at hz
  let l : V →ₗ[ℂ] ℂ := V.subtype
  have hd := hc.2.2.2.2.1 _ _ (P.zeroLevi.isPairTangent_maximalCompactOneParameter ht) u l
  have he (s : ℝ) : l (ρ (P.zeroLevi.maximalCompactOneParameter ht s) u) =
      (δ (P.zeroLevi.exp (s • t.val)) : ℂ) := by
    change (ρ (P.zeroLevi.maximalCompactOneParameter ht s) u).val = _
    rw [hc.1]
    change (δ (P.zeroLevi.exp (s • t.val)) : ℂ) * (show ℂ from u.val) = _
    rw [hu,mul_one]
  have hl : l (χ z • u) = χ z := by rw [map_smul,show l u = 1 from hu,smul_eq_mul,mul_one]
  simp only [he,hz,hl] at hd
  exact hd

theorem CharacterEvaluation.compact_derivative (f : P.CharacterEvaluation hp δ W)
    (t : P.zeroLevi.lieAlgebra) (ht : t ∈ P.zeroLevi.realKAlgebra) (c : ℂ)
    (hd : HasDerivAt (fun s : ℝ => (δ (P.zeroLevi.exp (s • t)) : ℂ)) c 0) (x : W.Space) :
    f.ev (W.lieAction ((1 : ℂ) ⊗ₜ[ℝ] j t) x) = c * f.ev x := by
  have hj : j t ∈ R.realKAlgebra := R.mem_realKAlgebra.mpr (P.zeroLevi.mem_realKAlgebra.mp ht)
  have he (s : ℝ) : R.maximalCompactOneParameter hj s =
      P.zeroLeviToCompact hp (P.zeroLevi.exp (s • t)) := by
    apply Subtype.ext
    change R.exp (s • j t) = (P.zeroLevi.exp (s • t) : G)
    rw [← map_smul, P.exp_zeroLeviLieMap]
  have h := W.isGKModule.2.2.1 _ _ (R.isPairTangent_maximalCompactOneParameter hj) x f.ev
  simp only [he, f.covariant, smul_eq_mul] at h
  exact h.unique (hd.mul_const (f.ev x))

namespace CompactInducingCartan
variable (D : CompactInducingCartan P) (C : R.CompatibleComplexStructure)

theorem covariance (f : P.CharacterEvaluation hp δ W) (Λ : Module.Dual ℂ D.K)
    (hd : ∀ t : D.T, HasDerivAt (fun s : ℝ => (δ (P.zeroLevi.exp (s • t.val)) : ℂ))
      (Λ (D.gen 0 t)) 0) (u : D.H) (x : W.Space) :
    f.ev (W.lieAction u.val.val x) = (D.diagonal C).restrictWeight Λ u * f.ev x := by
  have he (t : D.T) : f.ev (W.lieAction (D.gen 0 t).val x) = Λ (D.gen 0 t) * f.ev x := by
    rw [D.gen_compact]
    exact f.compact_derivative _ (D.compact t) _ (hd t) x
  let y := (D.diagonal C).T.symm (u,u)
  have hy : y.val = u.val.val := (D.diagonal C).diag_apply u
  obtain ⟨s,t,h⟩ := D.exists_fixed_parts y (hy.symm ▸ u.val.2)
  change _ = Λ y * f.ev x
  rw [← hy,h]
  change f.ev (W.lieAction ((D.gen 0 s).val + Complex.I • (D.gen 0 t).val) x) = _
  rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
    he,he,map_add,map_smul,smul_eq_mul,smul_eq_mul,add_mul,mul_assoc]

end CompactInducingCartan

/-- A parameter for an ambient representation, recording its imaginary split
restriction and the compact differential of the inducing character. -/
structure CompactInducingParameter (P : ParabolicPair R) (δ : P.zeroLeviSubgroup →* ℂˣ)
    (π : HilbertRepresentation.{v,w} G) where
  cartan : CompactInducingCartan P
  Λ : Module.Dual ℂ cartan.K
  ψ : R.envelopingCenter →ₐ[ℂ] ℂ
  parameter : IsHarishChandraParameter cartan.K Λ ψ
  infinitesimal : HasInfinitesimalCharacterOnHarishChandraModule R π.toFrechet ψ
  imaginary : ∀ a, (Λ (cartan.gen a 0)).re = 0
  differential : ∀ t : cartan.T, HasDerivAt (fun s : ℝ => (δ (P.zeroLevi.exp (s • t.val)) : ℂ))
    (Λ (cartan.gen 0 t)) 0

theorem CompactInducingParameter.isIrreducible [ConnectedSpace G]
    {π : HilbertRepresentation.{v,w} G} (p : P.CompactInducingParameter δ π)
    (C : R.CompatibleComplexStructure) (hu : π.IsUnitary) (hn : Nontrivial π.Space)
    (f : P.CharacterEvaluation hp δ (hilbertPairModule R π)) : π.IsIrreducible :=
  (p.cartan.diagonal C).isIrreducible (p.cartan.compact_split C) p.cartan.split
    p.cartan.compactConj_mem p.parameter p.infinitesimal
    (p.cartan.anti_imaginary C p.Λ p.imaginary) hu hn f
    (p.cartan.covariance C f p.Λ p.differential)

open private characterOfScalarAction from
  Langlands.Representation.RealReductive.TemperedInductionDecompositionProof

set_option maxHeartbeats 1400000 in
theorem exists_compactInducingParameter (hR : R.IsInnerType) (hP : P.IsMinimal)
    (hm : IsLieAbelian P.zeroLevi.lieAlgebra) (hδ : Continuous δ)
    (ν : P.ComplexDual) (hν : ∀ a, (ν a).re = 0) :
    Nonempty (P.CompactInducingParameter δ
      (P.normalizedInduction (HilbertRepresentation.ofCharacter δ hδ) ν)) := by
  let := P.compactSpace_zeroLeviSubgroup hP
  let σ := HilbertRepresentation.ofCharacter δ hδ
  have hM := P.zeroLevi_isInnerType_of_leviGroup (langlandsDecomposition A _ _ P hR).2.2.1
  have hi : σ.IsIrreducible := HilbertRepresentation.isIrreducible_ofCharacter _ _
  have hu : σ.IsUnitary := HilbertRepresentation.isUnitary_ofCharacter _ _
  have ha := P.zeroLevi.isAdmissible_of_isIrreducible_isUnitary σ hi hu
  have hchar := irreducibleAdmissibleCharacters A P.zeroLeviSubgroup P.zeroLevi σ.toFrechet hi ha
  have hHC := isHarishChandraModuleOf_harishChandra P.zeroLevi σ.toFrechet
  have hscalar := (hchar.2 _ _ hHC).1 hM
  have : Nontrivial σ.toFrechet.Space := hi.1
  have : Nontrivial (harishChandraSpace P.zeroLevi σ.toFrechet) := by
    apply Submodule.nontrivial_iff_ne_bot.mpr
    intro he
    have hc : IsClosed ((⊥ : Submodule ℂ σ.toFrechet.Space) : Set σ.toFrechet.Space) := by
      rw [Submodule.bot_coe]; exact isClosed_singleton
    have hd := topologicalClosure_harishChandraSpace P.zeroLevi σ.toFrechet
    rw [he,hc.submodule_topologicalClosure_eq] at hd
    exact bot_ne_top hd
  obtain ⟨χₘ,hχₘ⟩ := characterOfScalarAction P.zeroLevi _ hscalar
  have hc : HasInfinitesimalCharacterOnHarishChandraModule P.zeroLevi σ.toFrechet χₘ :=
    ⟨_,_,hHC,hχₘ⟩
  obtain ⟨X,hX⟩ := LieAlgebra.exists_isCartanSubalgebra_engel (K := ℝ) (L := P.zeroLevi.lieAlgebra)
  obtain ⟨g,hT⟩ := P.zeroLevi.exists_thetaStableCartan_conj hM hX
  obtain ⟨U,e,_,he,ht,hh,_,_,_,hInf⟩ := inducedInfinitesimalCharacter A _ _ P hR _ hT
  obtain ⟨Λₘ,hΛₘ⟩ := harishChandraParameterExistence _ _ ht χₘ
  obtain ⟨Λ,χ,hagree,hparam,hχ⟩ := (hInf σ Λₘ χₘ hΛₘ hc).1 ν
  have hk (Y : P.zeroLevi.lieAlgebra) : Y ∈ P.zeroLevi.realKAlgebra := by
    rw [P.zeroLevi.mem_realKAlgebra_iff_exp_smul]
    intro s
    rw [P.zeroLevi_maximalCompact]
    exact P.mem_maximalCompact_of_mem_zeroLeviSubgroup hP (P.zeroLevi.exp (s • Y)).prop
  let D : P.CompactInducingCartan := ⟨_,U,e,he,fun t => hk t.val,hh⟩
  refine ⟨D,Λ,χ,hparam,hχ,?_,?_⟩
  · intro a
    unfold CompactInducingCartan.gen
    rw [hagree,TensorProduct.tmul_zero,map_zero,map_zero,zero_add,hν]
  · intro t
    unfold CompactInducingCartan.gen
    rw [hagree,map_zero,add_zero]
    exact hasDerivAt_character_of_parameter hδ hm ht hΛₘ hc t (hk t.val)

/-- Unitary principal series of a connected complex group at a minimal pair
with abelian zero Levi Lie algebra, including singular parameters. -/
theorem isIrreducible_complexPrincipalSeries [ConnectedSpace G] (P : ParabolicPair R)
    (C : R.CompatibleComplexStructure) (hP : P.IsMinimal)
    (hm : IsLieAbelian P.zeroLevi.lieAlgebra) (χ : P.zeroLeviSubgroup →* ℂˣ)
    (hχ : Continuous χ) (ν : P.ComplexDual) (hν : ∀ a, (ν a).re = 0) :
    (P.normalizedInduction (HilbertRepresentation.ofCharacter χ hχ) ν).IsIrreducible := by
  let σ := HilbertRepresentation.ofCharacter χ hχ
  let := P.compactSpace_zeroLeviSubgroup hP
  have : Nontrivial σ.Space := inferInstanceAs (Nontrivial ℂ)
  obtain ⟨p⟩ := exists_compactInducingParameter R.isInnerType_of_connectedSpace hP hm hχ ν hν
  obtain ⟨f⟩ := exists_characterEvaluation hP (P.isNormalizedInduction_normalizedInduction ν σ)
    (isHarishChandraModel_hilbertPairModule R _)
  exact p.isIrreducible C (P.isUnitary_normalizedInduction_of_cartan σ ν
    (HilbertRepresentation.isUnitary_ofCharacter χ hχ) hν)
    (P.nontrivial_normalizedInduction σ ν) f

end Langlands.RealReductive.ParabolicPair
