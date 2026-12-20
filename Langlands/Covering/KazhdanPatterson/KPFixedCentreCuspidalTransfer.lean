import Langlands.Covering.KazhdanPatterson.KPFixedCentreCuspWitness
import Langlands.Covering.KazhdanPatterson.KPJacquetStarFormulaProof
import Langlands.Covering.KazhdanPatterson.KPSteinbergFamilyExtension
import Langlands.Covering.KazhdanPatterson.KPQuasicuspidalMaximalJacquet
import Langlands.Covering.KazhdanPatterson.KPCoveredLeviStarDetection
import Langlands.Covering.KazhdanPatterson.KPLeviTensorFromCharacters
import Langlands.Representation.CuspidalSupport.AssociationReduction
import Langlands.Representation.CuspidalSupport.CuspidalTensorProof

/-! # Cuspidal character transfer via vanishing of the proper Jacquet modules -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option Elab.async false
namespace Langlands.KazhdanPatterson
open GeneralLinear KTheory
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction

/-- A character lift to a supercuspidal linear representation is quasicuspidal.
Vanishing of the ordinary Jacquet module kills every regular Levi star value. -/
theorem IsKPCharacterLift.quasicuspidal {F : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] {n r : ℕ} [NeZero n]
    (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hr : 0 < r) (c : ℤ)
    (hc₀ : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ψ₀ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
    (hψ₀ : ∀ α x y, ψ₀ (typeASteinbergDefect α x y) = H⁻¹ x y) :
    let K := steinbergKPCocycle hc₀ ψ₀ n hn hA H 0
    let G := K.pointwiseMul (determinantTwist H c)
    ∀ (D₀ : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
      {ρ : Representation ℂ G.Extension V} {π : Representation ℂ (GeneralLinear r F) U},
      IsKPCharacterLift hn K H c D₀ ε ρ π → GeneralLinear.IsSupercuspidal π →
      IsKPQuasicuspidal G D₀ hn ρ := by
  dsimp only
  intro D₀ ε
  obtain ⟨hc, ψ, hψ, D, he, hD⟩ := exists_kpSteinbergFamily_extending hζ hn hA hH c hc₀ ψ₀ hψ₀ D₀
  subst ψ₀
  have heD := eq_of_heq hD
  subst D₀
  intro V U _ _ _ _ ρ π h hsc B hB
  let K := fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
  let G := (K r).pointwiseMul (determinantTwist H c)
  let := (D r).topology
  let X := SmoothRep.of π hsc.1.1
  let Y : KPGenuineSmoothRep.{0,0} G (D r).topology ε :=
    ⟨SmoothRep.of ρ h.2.2.2.choose.1, h.2.1⟩
  have hpos := CuspidalSupport.length_pos_of_pos B hr
  have hj := hsc.2 B hB 1
  rw [CuspidalSupport.conjugateUnipotent_one] at hj
  have hzero : Subsingleton (B.JacquetModule π) := (B.jacquetModuleEquiv π).injective.subsingleton
  apply (subsingleton_kpNormalizedJacquet_iff G (D r) hn ε B Y).mp
  let J := (kpNormalizedJacquet G (D r) hn ε B).obj Y
  have hf := kpNormalizedJacquet_hasFiniteLength_of_isIrreducible G (D r) hn ε B Y h.1
  rcases subsingleton_or_nontrivial J.obj with ht | ht
  · exact ht
  obtain ⟨x,a,hx,ha,hval⟩ := kpCoveredLeviStarDetection F n hζ hn hA H hH c hc ψ hψ D ε r B hpos J hf ht
  have hv := (kpJacquetStarFormula F n hζ hn hA H hH c hc ψ hψ D ε r B hpos X Y h x hx).1 hzero
  exact (ha (hval.unique hv)).elim

namespace KPTraceCoverData
open Global NumberField IsDedekindDomain Automorphic GlobalClassFieldTheory.Reciprocity
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {n r : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c) (v : HeightOneSpectrum (𝓞 K))
set_option quotPrecheck false
local notation "F" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "T" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ

/-- Existence of an irreducible supercuspidal ordinary component in the chosen coordinates. -/
def HasKPSupercuspidalSource (e : FiniteCompletion K v ≃+* F) (R : CuspidalOperatorRealization K r) : Prop :=
  ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℂ A) (π : Representation ℂ (GeneralLinear (r+1) F) A),
    IsCuspidalRealizationLocalComponent R v (π.comp (Matrix.GeneralLinearGroup.map e.toRingHom)) ∧
    π.IsIrreducible ∧ GeneralLinear.IsSupercuspidal π

/-- A fixed-centre target at a supercuspidal source place is a cuspidal pair. -/
theorem IsFixedCentreTarget.cuspidal
    {e : ∀ i : HeightOneSpectrum (𝓞 K), FiniteCompletion K i ≃+* (HeightOneSpectrum.adicAbv K i).Completion}
    {R : CuspidalOperatorRealization K r} {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
    {S : LocalSplitData (projection T)} {V U : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] {ρ : Representation ℂ (T).Extension V}
    {π : Representation ℂ (GeneralLinear (r+1) F) U}
    (ht : C.IsFixedCentreTarget v e R S Ω ρ π) (h : HasKPSupercuspidalSource v (e v) R) :
    C.HasCuspidalTarget v (e v) R Ω := by
  obtain ⟨A,_,_,τ,hτ,hi,hsc⟩ := h
  obtain ⟨i⟩ := hτ.nonempty_equiv (e v) ht.1 hi ht.2.2.2.2.1
  have hs := GeneralLinear.isSupercuspidal_of_equiv i hsc
  refine ⟨U,_,_,π,V,_,_,ρ,S,ht.1,ht.2,hs,?_⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  exact IsKPCharacterLift.quasicuspidal (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (kpFinitePlace_natCast_ne_zero v) (kpFinitePlace_rootsOfUnity_pow v)
    (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) (Or.inr rfl) (Nat.succ_pos r) c
    (C.hc (.inl v)) (kpFinitePlaceKernelCharacter hζ v C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v C.ρ C.hcoeff)
    S _ ht.2.2 hs

end KPTraceCoverData
end Langlands.KazhdanPatterson
