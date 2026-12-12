import Langlands.AllFieldBZ.Representation.Classification.OrderedSegmentProducts
import Langlands.JacquetLanglands.EssentiallySquareIntegrable
import Langlands.LocalField.LocalFieldData
import Langlands.Representation.Classification.ConstituentRelations

/-! # Essentially square-integrable representations as segment heads -/

namespace Langlands.AllFieldBZ

open Langlands.Classification (HasScalarCharacter)
open LocalFieldPackage.TopologicalData (Segment IsSegmentHead)

/-- Zelevinsky, *Induced representations of reductive p-adic groups II*, Theorem 9.3 and its
proof, with Bernstein and Zelevinsky's computation of central characters of induced
representations, for `GL_r(F)` over a nonarchimedean local field `F` and the segment heads
`L(Δ)` (`IsSegmentHead`: the unique irreducible quotients of `ρ × νρ × ⋯ × ν^(m-1) ρ`):

1. every irreducible essentially square-integrable representation of `GL_r(F)`, `r > 0`, is
   equivalent to some `L(Δ)` with `deg Δ = r`;
2. every `L(Δ)` is essentially square-integrable;
3. every `L(Δ)` has a central character, which agrees with `ω_ρ ^ m` on the roots of unity in
   `Fˣ` (the elements of `rootsOfUnity k F` for positive `k`), where `ω_ρ` is the central
   character of a representative of the base `ρ` and `m` is the length of `Δ`;
4. any two `L(Δ)` of the same segment are equivalent;
5. every segment `Δ` has an `L(Δ)`. -/
def SegmentHeadSquareIntegrableStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F],
    let T : (LocalFieldPackage.ofField F).TopologicalData := LocalFieldData.ofInstances F
    -- Part 1: essentially square-integrable representations are segment heads.
    (∀ (r : ℕ), 0 < r → ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
        (π : Representation ℂ (GeneralLinear r F) W),
        π.IsIrreducible → JacquetLanglands.IsEssentiallySquareIntegrable π →
        ∃ (Δ : Segment.{0, 0} T) (h : r = Δ.degree)
          (π' : SmoothRep.{0, 0, 0} ℂ (GeneralLinear Δ.degree F)),
          IsSegmentHead T Δ π' ∧
            Nonempty (π.Equiv (π'.representation.comp
              (GeneralLinear.reindex (finCongr h)).toMonoidHom))) ∧
    -- Part 2: segment heads are essentially square-integrable.
    (∀ (Δ : Segment.{0, 0} T) (π : SmoothRep.{0, 0, 0} ℂ (GeneralLinear Δ.degree F)),
        IsSegmentHead T Δ π → JacquetLanglands.IsEssentiallySquareIntegrable π.representation) ∧
    -- Part 3: the central character of a segment head on the roots of unity.
    (∀ (Δ : Segment.{0, 0} T)
        (A : GeneralLinear.SupercuspidalRep.{0, 0} (F := F) (n := Δ.rank)),
        Δ.base.IsRepresentedBy A →
      ∀ ωρ : Fˣ →* ℂˣ, HasScalarCharacter A.obj.representation GeneralLinear.scalar ωρ →
      ∀ π : SmoothRep.{0, 0, 0} ℂ (GeneralLinear Δ.degree F), IsSegmentHead T Δ π →
        ∃ ω : Fˣ →* ℂˣ, HasScalarCharacter π.representation GeneralLinear.scalar ω ∧
          ∀ (k : ℕ), 0 < k → ∀ ζ : rootsOfUnity k F, ω ζ = ωρ ζ ^ Δ.length) ∧
    -- Part 4: uniqueness of the segment head.
    (∀ (Δ : Segment.{0, 0} T) (π π' : SmoothRep.{0, 0, 0} ℂ (GeneralLinear Δ.degree F)),
        IsSegmentHead T Δ π → IsSegmentHead T Δ π' →
          Nonempty (π.representation.Equiv π'.representation)) ∧
    -- Part 5: existence of the segment head.
    ∀ Δ : Segment.{0, 0} T,
      ∃ π : SmoothRep.{0, 0, 0} ℂ (GeneralLinear Δ.degree F), IsSegmentHead T Δ π

end Langlands.AllFieldBZ
