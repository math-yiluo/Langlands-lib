import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Covering.KazhdanPatterson.KPScalarPowerValues
import Langlands.Covering.KazhdanPatterson.KPTwoCuspidalProduct
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.Representation.Classification.ConstituentRelations
import Langlands.Representation.Classification.Supercuspidal

/-! # Flicker's local metaplectic correspondence for the cover of `GL_2`

The statement `KPRankTwoLocalCorrespondenceStatement` of the local Theorem of §5.2 of Flicker,
*Automorphic forms on covering groups of GL(2)*, with part of its Corollary, for the
Kazhdan–Patterson cover of `GL_2(F)` with twist `0` over a nonarchimedean local field `F` of
characteristic zero containing the `n`-th roots of unity. A genuine representation corresponds to
a representation of `GL_2(F)` when the two satisfy Zou's character relation and their central
characters are related by `ω̃(s(zⁿ)) = ω(z)`. The statement says that every genuine irreducible
admissible representation corresponds to some representation, that the correspondence is
one-to-one, that every supercuspidal representation of `GL_2(F)` whose central character is trivial
on the `n`-th roots of unity comes from a genuine supercuspidal representation, and that for odd
`n` genuine supercuspidal representations correspond only to supercuspidal ones.

The statement is not proved here. -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

/-- **Flicker, the local Theorem of §5.2 and its Corollary, for the cover of `GL_2`.** Let `F`
be a nonarchimedean local field of characteristic zero containing `n` distinct `n`-th roots of
unity, and let `G̃` be the Kazhdan–Patterson cover of `GL_2(F)` with twist `0`, built from the
Hilbert symbol or its inverse, with local splitting data `D` and a faithful character `ε` of
`μ_n(F)`. Say that a genuine representation `π̃` corresponds to a representation `π` of `GL_2(F)`
if `π̃` lifts to `π` (`IsKPCharacterLift`) and their central characters `ω̃`, `ω` satisfy
`ω̃(s(zⁿ)) = ω(z)`. Then:

1. every genuine irreducible admissible `π̃` corresponds to some `π`;
2. if `π̃` corresponds to `π`, `π̃'` to `π'`, and `π ≃ π'`, then `π̃ ≅ π̃'`;
3. every irreducible supercuspidal `π` whose central character is trivial on `μ_n(F)`
   corresponds to some `π̃` all of whose proper Jacquet modules vanish
   (`IsKPQuasicuspidal`);
4. if `n` is odd and `π̃` has vanishing proper Jacquet modules and corresponds to `π`, then `π`
   is supercuspidal. -/
def KPRankTwoLocalCorrespondenceStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (hc : (typeASteinbergProjection 2 F).ker ≤ Subgroup.center (TypeASteinbergGroup 2 F))
      (ψ : (typeASteinbergProjection 2 F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F) :=
      steinbergKPCocycle hc ψ n hn hA H 0
    let G : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F) :=
      K.pointwiseMul (determinantTwist H 0)
    ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    letI := D.topology
    letI := D.isTopologicalGroup
    let Rep := KPGenuineSmoothRep.{0, 0} G D.topology ε
    -- `π̃` corresponds to `π`: Zou's character relation and the central character relation.
    let Corresponds (L : Rep) (W : Type) [AddCommGroup W] [Module ℂ W]
        (π : Representation ℂ (GeneralLinear 2 F) W) : Prop :=
      IsKPCharacterLift hn K H 0 D ε L.obj.representation π ∧
        ∃ (ω : Fˣ →* ℂˣ) (ωt : Subgroup.center G.Extension →* ℂˣ),
          HasScalarCharacter L.obj.representation (Subgroup.center G.Extension).subtype ωt ∧
          HasScalarCharacter π GeneralLinear.scalar ω ∧
          ∀ z : Fˣ, ωt ⟨scalarPowerLift G n z, scalarPowerLift_mem_center G n hA z⟩ = ω z
    (∀ L : Rep, L.obj.IsIrreducible → IsAdmissible L.obj.representation →
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
        (π : Representation ℂ (GeneralLinear 2 F) W), Corresponds L W π) ∧
    (∀ (L L' : Rep) (W W' : Type) [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
        [Module ℂ W'] (π : Representation ℂ (GeneralLinear 2 F) W)
        (π' : Representation ℂ (GeneralLinear 2 F) W'),
      Corresponds L W π → Corresponds L' W' π' → Nonempty (π.Equiv π') → Nonempty (L ≅ L')) ∧
    (∀ (W : Type) [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear 2 F) W)
        (ω : Fˣ →* ℂˣ),
      π.IsIrreducible → GeneralLinear.IsSupercuspidal π →
      HasScalarCharacter π GeneralLinear.scalar ω → (∀ a : rootsOfUnity n F, ω a = 1) →
        ∃ L : Rep, IsKPQuasicuspidal G D hn L.obj.representation ∧ Corresponds L W π) ∧
    (Odd n → ∀ (L : Rep) (W : Type) [AddCommGroup W] [Module ℂ W]
        (π : Representation ℂ (GeneralLinear 2 F) W),
      IsKPQuasicuspidal G D hn L.obj.representation → Corresponds L W π →
        GeneralLinear.IsSupercuspidal π)

end Langlands.KazhdanPatterson
