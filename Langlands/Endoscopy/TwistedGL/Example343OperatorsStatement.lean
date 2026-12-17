import Langlands.Endoscopy.TwistedGL.Example343Statement

/-! # Operators for the strings of lengths three and one -/

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear NormalizedIntertwining HarmonicAnalysis

universe u v

/-- Trivial representations on each factor of a standard Levi. -/
noncomputable def Example343.trivialBlocks {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    {n : ℕ} (B : BlockShape n) : Blocks.{u, max u v} F.canonicalTopologicalData B :=
  letI := F.canonicalTopologicalData.topology
  fun i => SmoothRep.of
    (Representation.trivial ℂ (GeneralLinear (B.size i) F.Carrier) (ULift.{max u v} ℂ))
    (fun _ => ⟨⊤, fun _ => rfl⟩)

open Example343

/-- The normalized intertwiner is regular and its value is bijective. -/
def NormalizedBijection {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} {B : BlockShape n} (r : Equiv.Perm (Fin B.length))
    (δ : Blocks.{u, max u v} F.canonicalTopologicalData B) (s : Fin B.length → ℂ) : Prop :=
  letI := F.canonicalTopologicalData.topology
  ∃ R : InducedMap F.canonicalTopologicalData B δ s (permutedBlocks r δ) (permutedParameter r s),
    IsNormalizedValue.{u,v} F ψ ν r δ s R ∧ Function.Bijective R

/-- Two normalized operators whose composite realizes an induction from a
coarser Levi as a quotient of the source and a submodule of the target. -/
def NormalizedQuotient {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} {C B : BlockShape n} (b a : Equiv.Perm (Fin C.length))
    (δ : Blocks.{u, max u v} F.canonicalTopologicalData C)
    (π : Blocks.{u, max u v} F.canonicalTopologicalData B) (s : Fin C.length → ℂ) : Prop :=
    letI := F.canonicalTopologicalData.topology
    let T := F.canonicalTopologicalData
    let δ₁ := permutedBlocks b δ
    let s₁ := permutedParameter (B := C) b s
    ∃ (R₂ : InducedMap T C δ s δ₁ s₁)
        (R₁ : InducedMap T (permutedShape C b) δ₁ s₁ (permutedBlocks (B := permutedShape C b) a δ₁)
          (permutedParameter (B := permutedShape C b) a s₁)),
      IsNormalizedValue.{u,v} F ψ ν (B := C) b δ s R₂ ∧
      IsNormalizedValue.{u,v} F ψ ν (B := permutedShape C b) a δ₁ s₁ R₁ ∧
      ∃ (q : InducedMap T C δ s π 0)
        (j : InducedMap T B π 0 (permutedBlocks (B := permutedShape C b) a δ₁)
          (permutedParameter (B := permutedShape C b) a s₁)),
        Function.Surjective q ∧ Function.Injective j ∧
        Representation.IntertwiningMap.comp j q = Representation.IntertwiningMap.comp R₁ R₂

/-- Normalized bijection, quotient realization and nonregularity at the three
positions of the diagram, on specified inducing data. -/
def Example343.OperatorConditions
    {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (δ : Blocks.{u, max u v} F.canonicalTopologicalData (BlockShape.singletons 4))
    (π : Blocks.{u, max u v} F.canonicalTopologicalData shape) : Prop :=
    let C := BlockShape.singletons 4
    let s : Fin 4 → ℂ := ![1, 0, 0, -1]
    let a := Equiv.swap (0 : Fin 4) 2
    let b := Equiv.swap (2 : Fin 4) 3
    let d := Equiv.swap (1 : Fin 4) 2
    NormalizedBijection.{u,v} F ψ ν d δ s ∧
    NormalizedQuotient.{u,v} F ψ ν b a δ π s ∧
    ¬ IsNormalizedHolomorphicAt.{u,v} F ψ ν (B := C) w δ ![0, -1, 0, 1]

/-- The genuine operators of Example 3.4.3 and the failure of regularity of
its dotted arrow as a family on the four singleton blocks. -/
def Example343OperatorsStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ),
    OperatorConditions.{u,v} F ψ ν (trivialBlocks.{u,v} F (BlockShape.singletons 4))
      (trivialBlocks.{u,v} F shape)

end Langlands.Endoscopy.TwistedGL
