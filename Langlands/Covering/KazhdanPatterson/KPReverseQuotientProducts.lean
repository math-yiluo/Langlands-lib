import Langlands.Covering.KazhdanPatterson.KPProductExchangeStep
import Langlands.Covering.KazhdanPatterson.KPSupportMatrixDiagonal

/-! # Reassociating embeddings and reversed quotients of products -/

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "𝓡" s:max => KPGenuineSmoothRep (𝒢 s) (LocalSplitData.topology (D s)) ε

/-- At the same ambient character `ω`, `X` embeds into an `IsKPInducedProduct` of
`(A,B)` and is a quotient of an `IsKPInducedProduct` of `(B,A)`. Both factors have
positive rank. Each product is isomorphic to normalized induction of an irreducible
metaplectic tensor witness. -/
def IsKPSubrepresentationAndReverseQuotient
    (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    {a b N : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N)
    (A : 𝓡 a) (B : 𝓡 b) (X : 𝓡 N) (ω : Subgroup.center (𝒢 N).Extension →* ℂˣ) : Prop :=
  let h' := (Nat.add_comm b a).trans h
  ∃ P Q : 𝓡 N,
    IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair a b ha hb h) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) ha hb h A B) ω P ∧
    IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair b a hb ha h') Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) hb ha h' B A) ω Q ∧
    (letI := (D N).topology; X.obj.IsSubrepresentation P.obj) ∧
    (letI := (D N).topology; X.obj.IsQuotient Q.obj)

variable [NeZero n]

section Pair

variable {a b N : ℕ} {ha : 0 < a} {hb : 0 < b} {h : a + b = N}
  {A : KPGenuineSmoothRep.{u, u} ((K a).pointwiseMul (determinantTwist H c)) (D a).topology ε}
  {B : KPGenuineSmoothRep.{u, u} ((K b).pointwiseMul (determinantTwist H c)) (D b).topology ε}
  {X : KPGenuineSmoothRep.{u, u} ((K N).pointwiseMul (determinantTwist H c)) (D N).topology ε}
  {ω : Subgroup.center ((K N).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}

/-- The scalar power values of an irreducible representation embedded into a product of
irreducible factors are the products of their scalar power values. -/
theorem IsKPSubrepresentationAndReverseQuotient.kpScalarPowerValue_eq_mul
    (hX : IsKPSubrepresentationAndReverseQuotient hn hA ha hb h A B X ω)
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hA' : letI := (D a).topology; A.obj.IsIrreducible)
    (hB' : letI := (D b).topology; B.obj.IsIrreducible)
    (hX' : letI := (D N).topology; X.obj.IsIrreducible) (z : Fˣ) :
    kpScalarPowerValue X z = kpScalarPowerValue A z * kpScalarPowerValue B z := by
  obtain ⟨P, _, hP, _, hsub, _⟩ := hX
  exact (hP.kpScalarPowerValue_of_isSubrepresentation hX' hsub z).trans
    ((hcalc.pair_scalar ha hb h hA' hB' hP).2 z)

omit [NeZero n] in
/-- A subrepresentation of `A × B` that is a quotient of `B × A` is irreducible when
it is nonzero and of finite length and the irreducible factors have disjoint weak
cuspidal supports. -/
theorem IsKPSubrepresentationAndReverseQuotient.isIrreducible_of_disjoint
    (hX : IsKPSubrepresentationAndReverseQuotient hn hA ha hb h A B X ω)
    (hcrit : KPProductIrreducibilityCriterionFor hn hA K H c D ε)
    (hsupport : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hA' : letI := (D a).topology; A.obj.IsIrreducible)
    (hB' : letI := (D b).topology; B.obj.IsIrreducible)
    (hdisj : KPWeakCuspidalSupportsDisjoint (hn := hn) (hA := hA) (BlockShape.ofPair a b ha hb h)
      (blockPairFamily (T := fun s => 𝓡 s) ha hb h A B))
    (hne : letI := (D N).topology; Nontrivial X.obj)
    (hfin : letI := (D N).topology; X.obj.HasFiniteLength) :
    letI := (D N).topology; X.obj.IsIrreducible := by
  obtain ⟨P, Q, hP, hQ, hsub, hquot⟩ := hX
  exact hcrit.pair ha hb h ((Nat.add_comm b a).trans h) hA' hB' hP hQ
    (fun m τ hτ => (hsupport.multiplicityOne_of_disjoint Nat.zero_lt_two
      (blockPairFamily_isIrreducible ha hb h A B hA' hB') hdisj m ω τ hτ).1)
    hne hfin hsub hquot

end Pair

section Reassociation

variable {a b d ab bd N : ℕ}
  {A : KPGenuineSmoothRep.{u, u} ((K a).pointwiseMul (determinantTwist H c)) (D a).topology ε}
  {B : KPGenuineSmoothRep.{u, u} ((K b).pointwiseMul (determinantTwist H c)) (D b).topology ε}
  {C : KPGenuineSmoothRep.{u, u} ((K d).pointwiseMul (determinantTwist H c)) (D d).topology ε}
  {S : KPGenuineSmoothRep.{u, u} ((K ab).pointwiseMul (determinantTwist H c)) (D ab).topology ε}
  {T : KPGenuineSmoothRep.{u, u} ((K bd).pointwiseMul (determinantTwist H c)) (D bd).topology ε}
  {X : KPGenuineSmoothRep.{u, u} ((K N).pointwiseMul (determinantTwist H c)) (D N).topology ε}
  {ωS : Subgroup.center ((K ab).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
  {ωT : Subgroup.center ((K bd).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
  {ω : Subgroup.center ((K N).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}

/-- If `S` embeds in `A × B` and is a quotient of `B × A`, the corresponding maps for
`S × C` and `C × S` can be reassociated through the irreducible product of `B` and `C`. -/
theorem KPProductCalculus.reassociate_reverseQuotient_right
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hab : a + b = ab) (hbd : b + d = bd) (hN : ab + d = N)
    (hA' : letI := (D a).topology; A.obj.IsIrreducible)
    (hB' : letI := (D b).topology; B.obj.IsIrreducible)
    (hC : letI := (D d).topology; C.obj.IsIrreducible)
    (hS : letI := (D ab).topology; S.obj.IsIrreducible)
    (hT : letI := (D bd).topology; T.obj.IsIrreducible)
    (hSprod : IsKPSubrepresentationAndReverseQuotient hn hA ha hb hab A B S ωS)
    (hX : IsKPSubrepresentationAndReverseQuotient hn hA (by omega) hd hN S C X ω)
    (hT₁ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair b d hb hd hbd) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) hb hd hbd B C) ωT T)
    (hT₂ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair d b hd hb (by omega)) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) hd hb (by omega) C B) ωT T) :
    IsKPSubrepresentationAndReverseQuotient hn hA ha (by omega) (by omega) A T X ω := by
  have habPos : 0 < ab := by omega
  have hbdPos : 0 < bd := by omega
  have hNew : a + bd = N := by omega
  have hNew' : bd + a = N := by omega
  have hSsc := hSprod.kpScalarPowerValue_eq_mul hcalc hA' hB' hS
  obtain ⟨I, J, hI, hJ, hsubS, hquotS⟩ := hSprod
  obtain ⟨P, Q, hP, hQ, hsubX, hquotX⟩ := hX
  obtain ⟨hgen, hsc⟩ := hcalc.pair_scalar habPos hd hN hS hC hP
  have hTsc (z : Fˣ) := (hT₁.kpScalarPowerValue_of_isSubrepresentation hT
    (SmoothRep.isSubrepresentation_self _) z).trans ((hcalc.pair_scalar hb hd hbd hB' hC hT₁).2 z)
  obtain ⟨U, hU⟩ := hcalc.exists_triple ha hb hd (by omega) hA' hB' hC hgen
    (fun z => by rw [hsc, hSsc])
  obtain ⟨V, hV⟩ := hcalc.exists_triple hd hb ha (by omega) hC hB' hA' hgen
    (fun z => by rw [hsc, hSsc]; ring)
  obtain ⟨R, hR⟩ := hcalc.exists_pair ha hbdPos hNew hA' hT hgen
    (fun z => by rw [hsc, hSsc, hTsc]; ring)
  obtain ⟨R', hR'⟩ := hcalc.exists_pair hbdPos ha hNew' hT hA' hgen
    (fun z => by rw [hsc, hSsc, hTsc]; ring)
  obtain ⟨ωA, hOneA⟩ := hcalc.exists_oneBlock_self ha hA'
  obtain ⟨ωC, hOneC⟩ := hcalc.exists_oneBlock_self hd hC
  have hPU := (hcalc.assoc.leftTriple ha hb hd hab hN hA' hB' hC hS hI hOneC hP hU).1 hsubS
  have hQV := (hcalc.assoc.rightTriple hd hb ha (by omega) (by omega) hC hB' hA' hS
    hOneC hJ hQ hV).2.1 hquotS
  obtain ⟨eU⟩ := (hcalc.assoc.rightTriple ha hb hd hbd hNew hA' hB' hC hT
    hOneA hT₁ hR hU).2.2 ⟨Iso.refl T⟩
  obtain ⟨eV⟩ := (hcalc.assoc.leftTriple hd hb ha (by omega) hNew' hC hB' hA' hT
    hT₂ hOneA hR' hV).2.2 ⟨Iso.refl T⟩
  let := (D N).topology
  refine ⟨R, R', hR, hR', ?_, ?_⟩
  · obtain ⟨f, hf⟩ := hsubX
    obtain ⟨g, hg⟩ := hPU.trans_iso ((ObjectProperty.ι _).mapIso eU.symm)
    exact ⟨f ≫ g, hg.comp hf⟩
  · obtain ⟨f, hf⟩ := hquotX
    obtain ⟨g, hg⟩ := hQV.trans_iso ((ObjectProperty.ι _).mapIso eV.symm)
    exact ⟨g ≫ f, hf.comp hg⟩

/-- If `T` embeds in `B × C` and is a quotient of `C × B`, the corresponding maps for
`A × T` and `T × A` can be reassociated through the irreducible product of `A` and `B`. -/
theorem KPProductCalculus.reassociate_reverseQuotient_left
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hab : a + b = ab) (hbd : b + d = bd) (hN : a + bd = N)
    (hA' : letI := (D a).topology; A.obj.IsIrreducible)
    (hB' : letI := (D b).topology; B.obj.IsIrreducible)
    (hC : letI := (D d).topology; C.obj.IsIrreducible)
    (hS : letI := (D ab).topology; S.obj.IsIrreducible)
    (hT : letI := (D bd).topology; T.obj.IsIrreducible)
    (hTprod : IsKPSubrepresentationAndReverseQuotient hn hA hb hd hbd B C T ωT)
    (hX : IsKPSubrepresentationAndReverseQuotient hn hA ha (by omega) hN A T X ω)
    (hS₁ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair a b ha hb hab) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) ha hb hab A B) ωS S)
    (hS₂ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair b a hb ha (by omega)) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) hb ha (by omega) B A) ωS S) :
    IsKPSubrepresentationAndReverseQuotient hn hA (by omega) hd (by omega) S C X ω := by
  have habPos : 0 < ab := by omega
  have hbdPos : 0 < bd := by omega
  have hNew : ab + d = N := by omega
  have hNew' : d + ab = N := by omega
  have hTsc := hTprod.kpScalarPowerValue_eq_mul hcalc hB' hC hT
  obtain ⟨I, J, hI, hJ, hsubT, hquotT⟩ := hTprod
  obtain ⟨P, Q, hP, hQ, hsubX, hquotX⟩ := hX
  obtain ⟨hgen, hsc⟩ := hcalc.pair_scalar ha hbdPos hN hA' hT hP
  have hSsc (z : Fˣ) := (hS₁.kpScalarPowerValue_of_isSubrepresentation hS
    (SmoothRep.isSubrepresentation_self _) z).trans ((hcalc.pair_scalar ha hb hab hA' hB' hS₁).2 z)
  obtain ⟨U, hU⟩ := hcalc.exists_triple ha hb hd (by omega) hA' hB' hC hgen
    (fun z => by rw [hsc, hTsc]; ring)
  obtain ⟨V, hV⟩ := hcalc.exists_triple hd hb ha (by omega) hC hB' hA' hgen
    (fun z => by rw [hsc, hTsc]; ring)
  obtain ⟨R, hR⟩ := hcalc.exists_pair habPos hd hNew hS hC hgen
    (fun z => by rw [hsc, hTsc, hSsc]; ring)
  obtain ⟨R', hR'⟩ := hcalc.exists_pair hd habPos hNew' hC hS hgen
    (fun z => by rw [hsc, hTsc, hSsc]; ring)
  obtain ⟨ωA, hOneA⟩ := hcalc.exists_oneBlock_self ha hA'
  obtain ⟨ωC, hOneC⟩ := hcalc.exists_oneBlock_self hd hC
  have hPU := (hcalc.assoc.rightTriple ha hb hd hbd hN hA' hB' hC hT hOneA hI hP hU).1 hsubT
  have hQV := (hcalc.assoc.leftTriple hd hb ha (by omega) (by omega) hC hB' hA' hT
    hJ hOneA hQ hV).2.1 hquotT
  obtain ⟨eU⟩ := (hcalc.assoc.leftTriple ha hb hd hab hNew hA' hB' hC hS
    hS₁ hOneC hR hU).2.2 ⟨Iso.refl S⟩
  obtain ⟨eV⟩ := (hcalc.assoc.rightTriple hd hb ha (by omega) hNew' hC hB' hA' hS
    hOneC hS₂ hR' hV).2.2 ⟨Iso.refl S⟩
  let := (D N).topology
  refine ⟨R, R', hR, hR', ?_, ?_⟩
  · obtain ⟨f, hf⟩ := hsubX
    obtain ⟨g, hg⟩ := hPU.trans_iso ((ObjectProperty.ι _).mapIso eU.symm)
    exact ⟨f ≫ g, hg.comp hf⟩
  · obtain ⟨f, hf⟩ := hquotX
    obtain ⟨g, hg⟩ := hQV.trans_iso ((ObjectProperty.ι _).mapIso eV.symm)
    exact ⟨g ≫ f, hf.comp hg⟩

end Reassociation

end Langlands.KazhdanPatterson
