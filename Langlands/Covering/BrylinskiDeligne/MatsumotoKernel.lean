import Langlands.Covering.BrylinskiDeligne.SteinbergPresentation

/-!
# The symbol comparison for a Steinberg kernel

For a homomorphism `p` out of the Steinberg group `SteinbergGroup F D`, a set of root
indices and a map `symbol : Fˣ → Fˣ → A` into a commutative group, `HasMatsumotoKernel`
says that the kernel of `p` is central and that one multiplicative equivalence
`A ≃* p.ker` sends each `symbol a b` to the torus defect `h_α(a) h_α(b) h_α(ab)⁻¹` at
every specified root `α`. This is the form of the conclusion of Matsumoto's
Corollary 5.11, read through Theorem 5.10, with the Steinberg cocycle of §5.
See `matsumoto-1969-sous-groupes-arithmetiques`, §5, printed pp. 23, 25–26 and 29–31,
SHA-256 `4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`.

`hasMatsumotoKernel_comp_iff` shows that the condition is unchanged when `p` is followed
by an injective homomorphism.
-/

namespace Langlands.Covering.BrylinskiDeligne.SteinbergGroup

variable {ι F A G H : Type*} [Field F] [CommGroup A] [Group G] [Group H]
  {D : SteinbergPresentationData ι}

/-- The projection has central kernel, and one multiplicative equivalence from the
coefficient group to the kernel sends each symbol to the torus defect at every
specified root. -/
def HasMatsumotoKernel (p : SteinbergGroup F D →* G) (roots : Set ι)
    (symbol : Fˣ → Fˣ → A) : Prop :=
  p.ker ≤ Subgroup.center (SteinbergGroup F D) ∧
  ∃ e : A ≃* p.ker, ∀ α ∈ roots, ∀ a b : Fˣ,
    (e (symbol a b) : SteinbergGroup F D) = torusDefect D α a b

/-- Following the projection by an injective homomorphism of targets does not change
its kernel, so the comparison holds for the composite exactly when it holds for the
projection. -/
theorem hasMatsumotoKernel_comp_iff (p : SteinbergGroup F D →* G) (q : G →* H)
    (hq : Function.Injective q) (roots : Set ι) (symbol : Fˣ → Fˣ → A) :
    HasMatsumotoKernel (q.comp p) roots symbol ↔ HasMatsumotoKernel p roots symbol := by
  let comparison (K : Subgroup (SteinbergGroup F D)) : Prop :=
    K ≤ Subgroup.center (SteinbergGroup F D) ∧
    ∃ e : A ≃* K, ∀ α ∈ roots, ∀ a b : Fˣ,
      (e (symbol a b) : SteinbergGroup F D) = torusDefect D α a b
  change comparison (q.comp p).ker ↔ comparison p.ker
  rw [MonoidHom.ker_comp_of_injective p q hq]

end Langlands.Covering.BrylinskiDeligne.SteinbergGroup
