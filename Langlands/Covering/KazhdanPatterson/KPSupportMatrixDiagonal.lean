import Langlands.Covering.KazhdanPatterson.KPJacquetInductionSupportCriterionStatement

/-! # Diagonal support matrices from disjoint weak cuspidal supports

If no weak equivalence class lies both in a weak cuspidal support of `π i` and in one of `π j`
for distinct blocks `i ≠ j`, every support matrix of the family `π` is diagonal
(`IsKPSupportMatrix.eq_zero_of_disjoint`): an entry `P i j` lies below its row sum, a weak
cuspidal support of `π i`, and below its column sum, one of `π j`. Combined with the support
criterion (`KPJacquetInductionSupportCriterionStatement`, restated for one family of cocycles
as `KPJacquetInductionSupportCriterionFor`), a metaplectic tensor product of such a family
occurs with Jordan–Hölder multiplicity one in the Jacquet module along the standard parabolic
of its shape, applied to its standard and to its opposite normalized induction
(`KPJacquetInductionSupportCriterionFor.multiplicityOne_of_disjoint`). -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

section Diagonal

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- Weak cuspidal supports of the blocks of a family are pairwise disjoint: for distinct blocks
`i ≠ j`, no weak equivalence class lies both in a weak cuspidal support of `π i` and in a weak
cuspidal support of `π j`. -/
def KPWeakCuspidalSupportsDisjoint {r : ℕ} (B : BlockShape r)
    (π : ∀ i : Fin B.length,
      KPGenuineSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c))
        (D (B.size i)).topology ε) : Prop :=
  ∀ i j, i ≠ j → ∀ S T : Multiset (KPWeakClass hn K H c D ε),
    IsKPWeakCuspidalSupport hn hA K H c D ε (π i) S →
    IsKPWeakCuspidalSupport hn hA K H c D ε (π j) T → ∀ x ∈ S, x ∉ T

/-- A support matrix of a family whose blocks have pairwise disjoint weak cuspidal supports is
diagonal. -/
theorem IsKPSupportMatrix.eq_zero_of_disjoint {r : ℕ} {B : BlockShape r}
    {π : ∀ i : Fin B.length,
      KPGenuineSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c))
        (D (B.size i)).topology ε}
    {P : Fin B.length → Fin B.length → Multiset (KPWeakClass hn K H c D ε)}
    (hP : IsKPSupportMatrix hn hA K H c D ε B π P)
    (hdisj : KPWeakCuspidalSupportsDisjoint (hn := hn) (hA := hA) B π)
    {i j : Fin B.length} (hij : i ≠ j) : P i j = 0 :=
  Multiset.eq_zero_of_forall_notMem fun x hx =>
    hdisj i j hij _ _ (hP.2.1 i) (hP.1 j) x
      (Multiset.mem_sum.2 ⟨j, Finset.mem_univ _, hx⟩)
      (Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, hx⟩)

end Diagonal

section CriterionFor

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- The conclusion of `KPJacquetInductionSupportCriterionStatement` for one family of cocycles
`K s`, one choice of splitting data `D` and one faithful character `ε`. -/
def KPJacquetInductionSupportCriterionFor : Prop :=
  ∀ (r : ℕ) (B : BlockShape r) (hB : 0 < B.length)
    (π : ∀ i : Fin B.length,
      KPGenuineSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c))
        (D (B.size i)).topology ε),
    (∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible) →
    ∀ (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
        ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
        (B.leviEmbedding F))
      (ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
      (τ : KPGenuineLeviSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c))
        (D r).topology ε B),
      IsGenuineMetaplecticTensorProduct B n ((K r).pointwiseMul (determinantTwist H c)) hn (D r)
        ε (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) hB π ω τ →
      (∀ P : Fin B.length → Fin B.length → Multiset (KPWeakClass hn K H c D ε),
        IsKPSupportMatrix hn hA K H c D ε B π P → ∀ i j, i ≠ j → P i j = 0) →
      letI := (D r).topology
      HasJordanHolderMultiplicity
          ((kpNormalizedJacquet ((K r).pointwiseMul (determinantTwist H c)) (D r) hn ε B).obj
            ((kpNormalizedInduction ((K r).pointwiseMul (determinantTwist H c)) (D r) hn ε
              B).obj τ)).obj.obj τ.obj.obj 1 ∧
        HasJordanHolderMultiplicity
          ((kpNormalizedJacquet ((K r).pointwiseMul (determinantTwist H c)) (D r) hn ε B).obj
            ((kpOppositeNormalizedInduction ((K r).pointwiseMul (determinantTwist H c)) (D r) hn
              ε B).obj τ)).obj.obj τ.obj.obj 1

end CriterionFor

/-- `KPJacquetInductionSupportCriterionStatement` gives `KPJacquetInductionSupportCriterionFor`
for the Kazhdan–Patterson cocycles. -/
theorem kpJacquetInductionSupportCriterionFor
    (hcrit : KPJacquetInductionSupportCriterionStatement.{u})
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨
      H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) (c : ℤ)
    (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
    (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
    (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
    (D : ∀ s, LocalSplitData (projection
      ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
    KPJacquetInductionSupportCriterionFor hn hA
      (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D ε := by
  have h := hcrit F n hζ hn hA H hH c hc ψ hψ D ε
  exact h

section Multiplicity

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- Under the support criterion, a metaplectic tensor product `τ` of irreducible
representations with pairwise disjoint weak cuspidal supports occurs with Jordan–Hölder
multiplicity one in the normalized Jacquet module along the standard parabolic of `B`, applied
respectively to the standard normalized induction of `τ` and to the normalized induction of
`τ` from the opposite parabolic. -/
theorem KPJacquetInductionSupportCriterionFor.multiplicityOne_of_disjoint
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    {r : ℕ} {B : BlockShape r} (hB : 0 < B.length)
    {π : ∀ i : Fin B.length,
      KPGenuineSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c))
        (D (B.size i)).topology ε}
    (hπ : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (hdisj : KPWeakCuspidalSupportsDisjoint (hn := hn) (hA := hA) B π)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
      ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
      (B.leviEmbedding F))
    (ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c))
      (D r).topology ε B)
    (hτ : IsGenuineMetaplecticTensorProduct B n ((K r).pointwiseMul (determinantTwist H c)) hn
      (D r) ε (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) hB π ω τ) :
    letI := (D r).topology
    HasJordanHolderMultiplicity
        ((kpNormalizedJacquet ((K r).pointwiseMul (determinantTwist H c)) (D r) hn ε B).obj
          ((kpNormalizedInduction ((K r).pointwiseMul (determinantTwist H c)) (D r) hn ε
            B).obj τ)).obj.obj τ.obj.obj 1 ∧
      HasJordanHolderMultiplicity
        ((kpNormalizedJacquet ((K r).pointwiseMul (determinantTwist H c)) (D r) hn ε B).obj
          ((kpOppositeNormalizedInduction ((K r).pointwiseMul (determinantTwist H c)) (D r) hn
            ε B).obj τ)).obj.obj τ.obj.obj 1 :=
  hcrit r B hB π hπ m ω τ hτ fun _ hP _ _ hij => hP.eq_zero_of_disjoint hdisj hij

end Multiplicity

end Langlands.KazhdanPatterson
