import Langlands.Covering.KazhdanPatterson.KPWeakCuspidalSupportUniform
import Langlands.Covering.KazhdanPatterson.KPQuasicuspidalWeakSupport
import Langlands.Covering.KazhdanPatterson.KPSupportMatrixDiagonal

/-! # Multiplicity one for a quasicuspidal factor against a factor avoiding its class

Every weak cuspidal support of an irreducible quasicuspidal genuine representation `ρ` with a
central character is `{[ρ]}` (`IsKPWeakCuspidalSupport.eq_singleton_of_quasicuspidal`). Hence,
if `X` avoids `[ρ]` (`KPAvoidsWeakClass`: no weak cuspidal support of `X` contains `[ρ]`), the
pair `(ρ, X)` has disjoint weak cuspidal supports (`kpWeakCuspidalSupportsDisjoint_pair`), so
every support matrix is diagonal, and under the support criterion a metaplectic
tensor product `(ρ ⊗ X)_ω` occurs with multiplicity one in the Jacquet module of its normalized
induction (`KPJacquetInductionSupportCriterionFor.multiplicityOne_quasicuspidal_pair`). -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open CuspidalSupport.LeviAdmissibility (oneBlock)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

variable (hn hA K H c D ε) in
/-- A genuine representation `X` of the cover of `GL_t(F)` avoids the weak class `x` when no
weak cuspidal support of `X` contains `x`. -/
def KPAvoidsWeakClass {t : ℕ}
    (X : KPGenuineSmoothRep.{u, u} ((K t).pointwiseMul (determinantTwist H c)) (D t).topology ε)
    (x : KPWeakClass hn K H c D ε) : Prop :=
  ∀ T, IsKPWeakCuspidalSupport hn hA K H c D ε X T → x ∉ T

/-- Every weak cuspidal support of an irreducible quasicuspidal genuine representation `ρ` with
central character `ω` is the one-element multiset `{[ρ]}`. -/
theorem IsKPWeakCuspidalSupport.eq_singleton_of_quasicuspidal
    (hfac : KPTensorFactorsFor hn hA K H c D ε) {d : ℕ} (hd : 0 < d)
    {ρ : KPGenuineSmoothRep.{u, u} ((K d).pointwiseMul (determinantTwist H c)) (D d).topology ε}
    (hρ : letI := (D d).topology; ρ.obj.IsIrreducible)
    (hcusp : letI := (D d).topology
      IsKPQuasicuspidal ((K d).pointwiseMul (determinantTwist H c)) (D d) hn
        ρ.obj.representation)
    (ω : Subgroup.center ((K d).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (hω : letI := (D d).topology
      ∀ (z : Subgroup.center ((K d).pointwiseMul (determinantTwist H c)).Extension) (v : ρ.obj),
        ρ.obj.representation (z : ((K d).pointwiseMul (determinantTwist H c)).Extension) v =
          (ω z : ℂ) • v)
    {S : Multiset (KPWeakClass hn K H c D ε)}
    (hS : IsKPWeakCuspidalSupport hn hA K H c D ε ρ S) :
    S = {kpWeakClassOf hn K H c D ε ρ hρ} := by
  obtain ⟨hJ, hq, hsub⟩ := IsKPQuasicuspidal.oneBlockDatum (hA := hA) hd hρ hcusp ω hω
  exact IsKPWeakCuspidalSupport.eq_of_size_eq hn hA K H c D ε hfac hd (oneBlock d hd)
    Nat.one_pos (fun _ => rfl) ρ hρ (oneBlockTrivialMapData hd (K d) H c) ω (fun _ => ρ)
    (fun _ => hρ) _ hJ hq hsub hS

/-- If `ρ` is irreducible and quasicuspidal with a central character and no weak cuspidal
support of `X` contains `[ρ]`, then the pair `(ρ, X)` has disjoint weak cuspidal supports. -/
theorem kpWeakCuspidalSupportsDisjoint_pair
    (hfac : KPTensorFactorsFor hn hA K H c D ε) {d t N : ℕ} (hd : 0 < d) (ht : 0 < t)
    (h : d + t = N)
    {ρ : KPGenuineSmoothRep.{u, u} ((K d).pointwiseMul (determinantTwist H c)) (D d).topology ε}
    (hρ : letI := (D d).topology; ρ.obj.IsIrreducible)
    (hcusp : letI := (D d).topology
      IsKPQuasicuspidal ((K d).pointwiseMul (determinantTwist H c)) (D d) hn
        ρ.obj.representation)
    (ω : Subgroup.center ((K d).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (hω : letI := (D d).topology
      ∀ (z : Subgroup.center ((K d).pointwiseMul (determinantTwist H c)).Extension) (v : ρ.obj),
        ρ.obj.representation (z : ((K d).pointwiseMul (determinantTwist H c)).Extension) v =
          (ω z : ℂ) • v)
    {X : KPGenuineSmoothRep.{u, u} ((K t).pointwiseMul (determinantTwist H c)) (D t).topology ε}
    (hX : KPAvoidsWeakClass hn hA K H c D ε X (kpWeakClassOf hn K H c D ε ρ hρ)) :
    KPWeakCuspidalSupportsDisjoint (hn := hn) (hA := hA) (BlockShape.ofPair d t hd ht h)
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) hd ht h ρ X) := by
  intro i j hij S T hS hT x hxS hxT
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · have hS' := IsKPWeakCuspidalSupport.eq_singleton_of_quasicuspidal hfac hd hρ hcusp ω hω hS
    rw [hS', Multiset.mem_singleton] at hxS
    exact hX T hT (hxS ▸ hxT)
  · have hT' := IsKPWeakCuspidalSupport.eq_singleton_of_quasicuspidal hfac hd hρ hcusp ω hω hT
    rw [hT', Multiset.mem_singleton] at hxT
    exact hX S hS (hxT ▸ hxS)
  · exact hij rfl

/-- Under the support criterion, a metaplectic tensor product `(ρ ⊗ X)_ω` of an irreducible
quasicuspidal `ρ` with a central character and an irreducible `X` none of whose weak cuspidal
supports contains `[ρ]` occurs with Jordan–Hölder multiplicity one in the normalized Jacquet
module along `(d, t)` of its normalized induction (and of its opposite normalized
induction). -/
theorem KPJacquetInductionSupportCriterionFor.multiplicityOne_quasicuspidal_pair
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε) {d t N : ℕ} (hd : 0 < d) (ht : 0 < t)
    (h : d + t = N)
    {ρ : KPGenuineSmoothRep.{u, u} ((K d).pointwiseMul (determinantTwist H c)) (D d).topology ε}
    (hρ : letI := (D d).topology; ρ.obj.IsIrreducible)
    (hcusp : letI := (D d).topology
      IsKPQuasicuspidal ((K d).pointwiseMul (determinantTwist H c)) (D d) hn
        ρ.obj.representation)
    (ωρ : Subgroup.center ((K d).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (hωρ : letI := (D d).topology
      ∀ (z : Subgroup.center ((K d).pointwiseMul (determinantTwist H c)).Extension) (v : ρ.obj),
        ρ.obj.representation (z : ((K d).pointwiseMul (determinantTwist H c)).Extension) v =
          (ωρ z : ℂ) • v)
    {X : KPGenuineSmoothRep.{u, u} ((K t).pointwiseMul (determinantTwist H c)) (D t).topology ε}
    (hXirr : letI := (D t).topology; X.obj.IsIrreducible)
    (hX : KPAvoidsWeakClass hn hA K H c D ε X (kpWeakClassOf hn K H c D ε ρ hρ))
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.ofPair d t hd ht h)
        (fun i => K ((BlockShape.ofPair d t hd ht h).size i)) H c)
      ((K N).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
      ((BlockShape.ofPair d t hd ht h).leviEmbedding F))
    (ω : Subgroup.center ((K N).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} ((K N).pointwiseMul (determinantTwist H c))
      (D N).topology ε (BlockShape.ofPair d t hd ht h))
    (hτ : IsGenuineMetaplecticTensorProduct (BlockShape.ofPair d t hd ht h) n
      ((K N).pointwiseMul (determinantTwist H c)) hn (D N) ε
      (fun i => K ((BlockShape.ofPair d t hd ht h).size i)) H c m hA
      (fun i => D ((BlockShape.ofPair d t hd ht h).size i)) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) hd ht h ρ X) ω τ) :
    letI := (D N).topology
    HasJordanHolderMultiplicity
        ((kpNormalizedJacquet ((K N).pointwiseMul (determinantTwist H c)) (D N) hn ε
          (BlockShape.ofPair d t hd ht h)).obj
          ((kpNormalizedInduction ((K N).pointwiseMul (determinantTwist H c)) (D N) hn ε
            (BlockShape.ofPair d t hd ht h)).obj τ)).obj.obj τ.obj.obj 1 ∧
      HasJordanHolderMultiplicity
        ((kpNormalizedJacquet ((K N).pointwiseMul (determinantTwist H c)) (D N) hn ε
          (BlockShape.ofPair d t hd ht h)).obj
          ((kpOppositeNormalizedInduction ((K N).pointwiseMul (determinantTwist H c)) (D N) hn
            ε (BlockShape.ofPair d t hd ht h)).obj τ)).obj.obj τ.obj.obj 1 := by
  have hπ : ∀ i, letI := (D ((BlockShape.ofPair d t hd ht h).size i)).topology
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) hd ht h ρ X
          i).obj.IsIrreducible := by
    intro i
    fin_cases i
    exacts [hρ, hXirr]
  exact hcrit.multiplicityOne_of_disjoint Nat.zero_lt_two hπ
    (kpWeakCuspidalSupportsDisjoint_pair hfac hd ht h hρ hcusp ωρ hωρ hX) m ω τ hτ

end Family

end Langlands.KazhdanPatterson
