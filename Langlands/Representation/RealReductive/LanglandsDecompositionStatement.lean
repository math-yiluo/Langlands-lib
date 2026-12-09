import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.Levi
import Langlands.Representation.RealReductive.LeviGroup

/-! # The Langlands decomposition for groups of inner type -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- For a linear real reductive group of inner type, the induction subgroup of a
parabolic pair is the full parabolic subgroup. Its Levi is the intersection of the
parabolic with its Cartan conjugate. The Levi inherits inner type and connected real
points. See Clozel–Delorme 1990, §1.2, printed p. 197, and Knapp 1986, §V.5,
printed p. 133. The connectedness of a torus centralizer is Borel 1991,
Corollary 11.12, printed p. 152. -/
def LanglandsDecompositionStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R),
    R.IsInnerType →
    P.inductionSubgroup = P.parabolicSubgroup ∧
      P.leviSubgroup = P.parabolicSubgroup ⊓ P.parabolicSubgroup.map R.cartan.toMonoidHom ∧
      P.leviGroup.IsInnerType ∧
      (R.IsConnectedRealPoints → P.leviGroup.IsConnectedRealPoints)

end Langlands.RealReductive
