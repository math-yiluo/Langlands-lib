import Langlands.Endoscopy.LClassNormalization

/-! # The L-parameter of a representation of a general linear block

For a p-adic field `F`, a map `c` on Weil–Deligne classes of all positive ranks with values
in classes of representations of `GL_n(F)` (a candidate local Langlands correspondence), a
homomorphism `ι` from the local Weil group of `F` to a group `W'`, and an L-parameter `φ` of
`W'`, the predicate `IsGLParameterOf` says that a representation `τ` of `GL_n(F)` is
isomorphic to a representative of the class that `c` attaches to the L-class of `φ ∘ ι`.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.Endoscopy.Parameter Langlands.Correspondence Langlands.Weil.Local

universe uF uP uA y z

/-- Through `ι : W_F →* W'`, the L-parameter `φ` of `W'` is the parameter of `τ` under `c`:
for the L-parameter `φ'` of the local Weil group `W_F` with `φ'(w, x) = φ(ι w, x)`, the class
`GLNormalization.onLClasses F c n (lClassOf φ')` has a representative isomorphic to `τ`. -/
def IsGLParameterOf {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
    (c : FullMap.{uF, uP, uA} F) (n : ℕ+) {W' : Type y} [Group W'] [TopologicalSpace W']
    (ι : localWeilGroup F →* W') (φ : LRep .nonarchimedean W' n)
    {V : Type z} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (GL (Fin n) F.Carrier) V) : Prop :=
  letI : TopologicalSpace (GeneralLinear (n : ℕ) F.Carrier) :=
    F.canonicalGeneralLinearTopology (n : ℕ)
  letI : IsTopologicalGroup (GeneralLinear (n : ℕ) F.Carrier) :=
    F.canonicalGeneralLinearTopologicalGroup (n : ℕ)
  ∃ φ' : LRep .nonarchimedean (localWeilGroup F) n,
    (∀ (w : localWeilGroup F) (x : SL₂), φ'.val (w, x) = φ.val (ι w, x)) ∧
    ∃ A : AutomorphicObject.{uF, uA} F n,
      automorphicClassOf F A = GLNormalization.onLClasses F c n (lClassOf φ') ∧
      Nonempty (A.obj.representation.Equiv τ)

end Langlands.Endoscopy.GenericIntertwining
