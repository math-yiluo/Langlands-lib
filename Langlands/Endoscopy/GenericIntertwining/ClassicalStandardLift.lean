import Langlands.Endoscopy.GenericIntertwining.ClassicalGLParameter
import Langlands.Endoscopy.GenericIntertwining.ClassicalPacketOccurrence
import Langlands.Endoscopy.GenericIntertwining.ClassicalBlockPairs
import Langlands.Endoscopy.CoTempered.StarRealization
import Langlands.Correspondence.BaseReciprocityCoherence
import Langlands.Endoscopy.WhittakerTwist
import Langlands.Endoscopy.GLTwist
import Langlands.Representation.Whittaker.EntrywiseCharacter
import Langlands.LocalField.PadicBridge

/-! # Packet systems compatible with the standard lift

For a p-adic field `F`, the predicate `IsTemperedStandardLiftAt F ψF cGL L x` says that at
a key `x` of the ordinary table of a local packet system `L` over `W_F` (the indices of the
symplectic and orthogonal groups), whose parameter is tempered, the principal data of `L`
are those of the standard lift of the parameter to `GL_N(F)`, `N` the standard degree: the
group is `GL_N(F)` with its pinned outer involution, the representation is attached by `cGL`
to the parameter, and the extension operator is Whittaker normalized for the additive
character `ψF`. `TemperedStandardLiftBelow F ψF cGL L N` asks this at every tempered key of
standard degree below `N`.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.Endoscopy.Classification Langlands.Endoscopy.Parameter
open Langlands.Correspondence Langlands.Weil.Local Langlands.Whittaker Langlands.GeneralLinear
open scoped Langlands.PadicField.CanonicalLocalField

universe u uP uA v w i g r o a

/-- The representation of `GL_N(F)` carried by the principal data of `L` at the key `x`,
through a topological group isomorphism `e` of `GL_N(F)` with their group. -/
abbrev standardLiftRep {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F))
    (x : Key (W := localWeilGroup F) none)
    (e : GL (Fin x.G.degree) F.Carrier ≃ₜ* ((L.transfer none).gl x).glGroup.X) :
    Representation ℂ (GL (Fin x.G.degree) F.Carrier)
      (((L.transfer none).gl x).glGroup.model ((L.transfer none).gl x).rep) :=
  (((L.transfer none).gl x).glGroup.model ((L.transfer none).gl x).rep).representation.comp
    e.toMulEquiv.toMonoidHom

/-- At the key `x` of the ordinary table of `L` (`N = x.G.degree`), the parameter is
tempered and the principal data `D = (L.transfer none).gl x` are those of its standard lift:
there is a topological group isomorphism `e : GL_N(F) ≃ D.glGroup.X` such that
* `e` carries the pinned involution `θ(g) = J' (g⁻¹)ᵀ J'⁻¹` of `GL_N(F)` to `D.twist`;
* the extension `D.extension` is the operator of a Whittaker twist (`WhittakerTwist`) for
  `θ`, the representation `D.rep ∘ e` and a Whittaker functional for the upper unipotent
  subgroup and the character `u ↦ ψF (∑ u_{i,i+1})`;
* the parameter of `x` is the class of a tempered Arthur parameter whose restriction `φ`
  (`RepresentsTemperedParameter`) is, through `baseWeilEquiv F`, a parameter `φ₀` of
  `ClassicalReflection.Tower.base F`, and for `N > 0` the representation `D.rep ∘ e` is
  attached to `φ₀` by `cGL` (`IsGLParameterOf`). -/
def IsTemperedStandardLiftAt {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψF : AddChar F.Carrier ℂ) (cGL : FullMap.{u, uP, uA} F)
    (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F))
    (x : Key (W := localWeilGroup F) none) : Prop :=
  ∃ e : GL (Fin x.G.degree) F.Carrier ≃ₜ* ((L.transfer none).gl x).glGroup.X,
    (∀ g, e (Shimura.KottwitzDual.twist x.G.degree F.Carrier g) =
      ((L.transfer none).gl x).twist (e g)) ∧
    (∃ (Ω : functionals (upperUnipotent x.G.degree F.Carrier)
          (entrywiseCharacter ψF x.G.degree) (standardLiftRep L x e))
        (T : WhittakerTwist (glTwist (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier) x.G.degree
          (one_mul _)) (standardLiftRep L x e) Ω),
        ∀ v, ((L.transfer none).gl x).extension v = T.op v) ∧
    ∃ φ : LRep .nonarchimedean x.G.Weil x.G.degree,
      RepresentsTemperedParameter x.G x.ψ φ ∧
      ∃ φ₀ : LRep .nonarchimedean (ClassicalReflection.Tower.base F) x.G.degree,
        (∀ (w : x.G.Weil) (y : SL₂), φ.val (w, y) =
          φ₀.val (baseWeilEquiv F (CoTempered.ground _ w), y)) ∧
        ∀ hN : 0 < x.G.degree,
          IsGLParameterOf F cGL ⟨x.G.degree, hN⟩ (baseWeilEquiv F).toMulEquiv.toMonoidHom φ₀
            (standardLiftRep L x e)

/-- Every key of the ordinary table of `L` with tempered parameter and standard degree below
`N` satisfies `IsTemperedStandardLiftAt`. -/
def TemperedStandardLiftBelow {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψF : AddChar F.Carrier ℂ) (cGL : FullMap.{u, uP, uA} F)
    (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F)) (N : ℕ) : Prop :=
  ∀ x : Key (W := localWeilGroup F) none, x.G.degree < N → x.G.Tempered x.ψ →
    IsTemperedStandardLiftAt F ψF cGL L x

end Langlands.Endoscopy.GenericIntertwining
