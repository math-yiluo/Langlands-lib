import Langlands.Stabilization.Elliptic.RegularOrbitalData
import Langlands.Stabilization.Elliptic.RegularInnerForm
import Langlands.Stabilization.Elliptic.GlobalObstruction
import Langlands.Stabilization.Elliptic.RegularFibreCount

/-! # From the regular rational sum to the sum over pairs -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.AlgebraicGeometry GroupScheme Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

namespace RegularSetting

variable (S : RegularSetting F G) (z : StrongClass F S.J)

/-- The obstruction selected from the graph in §6.5. -/
def obs (a : AdelicClasses F G (S.e.image z)) : kottwitzGroup z.rep.a →* ℂˣ :=
  Classical.epsilon ((S.datum z).HasObstruction a)

variable (m : RegularOrbitalData S.e) (f : AdelicGroupPoints F G → ℂ)

/-- Individual terms of the inner sum in (9.6.5). -/
def weighted (p : RegularPair F S.J) (a : AdelicClasses F G (S.e.image p.1)) : ℂ :=
  (S.obs p.1 a p.2 : ℂ) * m.normalized f p.1 a

/-- The κ-orbital integral for a regular pair. -/
def kappaOrbital (p : RegularPair F S.J) : ℂ := ∑ᶠ a, S.weighted m f p a

end RegularSetting

/-- The unstarred regular analogue of (9.6.5), class by class and globally, with
finite support before summation. -/
def RegularExpansionStatement : Prop :=
  GlobalTorusTateNakayamaStatement → TorusShaDualityStatement →
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] (S : RegularSetting F G) (m : RegularOrbitalData S.e)
    (f : AdelicGroupPoints F G → ℂ), Continuous f → HasCompactSupport f →
    (∀ (z : StrongClass F S.J) (a : AdelicClasses F G (S.e.image z)),
      (S.datum z).HasObstruction a (S.obs z a)) ∧
    {q : Σ z : StrongClass F S.J, RationalClasses F G (S.e.image z) |
      m.rationalValue f q.1 q.2 ≠ 0}.Finite ∧
    {q : Σ p : RegularPair F S.J, AdelicClasses F G (S.e.image p.1) |
      S.weighted m f q.1 q.2 ≠ 0}.Finite ∧
    (∀ z : StrongClass F S.J,
      (∑ᶠ c, m.rationalValue f z c) =
        (groupTau S.a : ℂ) * ∑ᶠ κ, S.kappaOrbital m f ⟨z, κ⟩) ∧
    m.regularTerm f = (groupTau S.a : ℂ) * ∑ᶠ p, S.kappaOrbital m f p

end Langlands.Stabilization.Elliptic
