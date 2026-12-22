import Langlands.Stabilization.Geometric.Descent.LocalizedCentralizer
import Langlands.Stabilization.Geometric.Descent.GlobalLocalization
import Langlands.Stabilization.Geometric.Descent.InvariantOrbit

/-! # Local descent from a global centralizer with trivial central quotient -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.Geometric.Descent.TrivialQuotient

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F]

/-- The identity extension with the rank-zero torus as kernel. -/
def extension [CharZero F] (G : MultipleGroup F) : CentralExtension G G where
  index := id
  map _ := 𝟙 _
  mapSC _ := 𝟙 _
  lift _ := by simp
  compatible := by
    obtain ⟨f, hf, _⟩ := G.isClass
    refine ⟨f, hf, f, hf, ?_, ?_⟩
    · intro i j T a x
      change _ ≫ 𝟙 _ = (f.ψ i j).toFun a (x ≫ 𝟙 _)
      simp
    · intro i j σ
      exact (Category.comp_id _).symm
  kernel := torus G
  bijective := Function.bijective_id
  quotient i := (quotient (G.component i).reductive).quotient

variable [NumberField F]

/-- The identity extension globally, using the identity on every local component. -/
def globalExtension (G : GlobalKGroup F) : GlobalCentralExtension G G where
  toCentralExtension := extension G.toMultipleGroup
  globalKernel := globalTorus G
  kernel_eq := rfl
  localExtension v := extension (G.localGroup v).toMultipleGroup
  localKernel_eq _ := rfl
  localizes := by
    intro v i
    refine ⟨rfl, ?_⟩
    simp [extension]

variable {G H : GlobalKGroup F} (S : Finset (Place F))
    {i : G.Index} {j : H.Index} (x : (G.component i).points)
    {f : (H.component j).G ⟶ (G.component i).G}
    (hf : ((G.component i).G.pointCentralizer x).IsRepresentedBy f)

include hf in
theorem represents_descendant :
    (SubgroupFunctor.range (descendantι (G.component i).reductive x (𝟙 _))).IsRepresentedBy f := by
  rw [(ConnectedCentralizer.descendant_represents (G.component i).reductive x
    (ConnectedCentralizer.reductive _ x hf (H.component j).reductive)).2]
  exact hf

/-- Use the chosen localizations of the two global components to present
all the local descendants in the set of places. -/
def localDescendant : LocalDescendant (globalExtension G) (j := G.indices S i)
    (G.rationalAt S i x) (H.indices S j) where
  map v := ((H.localization v.val).component j).mapHom ((G.localization v.val).component i) f
  represents v := ((G.localization v.val).component i).represents_descendant x
    ((H.localization v.val).component j) hf

theorem inclusion_rationalAt (a : (H.component j).points) :
    (localDescendant S x hf).inclusion (H.rationalAt S j a) =
      G.rationalAt S i (rationalPoints.map f a) := by
  funext v
  exact ((H.localization v.val).component j).mapHom_onPoints
    ((G.localization v.val).component i) f a

include hf in
theorem connected_at (v : S) : ConnectedSpace
    (fullCentralizer ((G.localGroup v.val).component (G.indices S i v)).reductive
      (G.rationalAt S i x v)).group.X.left :=
  (((G.localization v.val).component i).centralizer_reductive x hf (H.component j).reductive).connectedSpace

variable {Z : GlobalCentralTorus H} {ζ : Z.Character} {T : GeometricTests ζ S}
    (D : DistributionBasis ζ S T)
    (h : ConjugationCompatible ((localDescendant S x hf).testValues T)
      (D.invariantUnipAt (H.indices S j)))

theorem orbitSum (c : D.Γ → ℂ) (a : ↥(D.ΓunipAt (H.indices S j))) :
    (localDescendant S x hf).invariantOrbitSum h c a = c a.val :=
  (localDescendant S x hf).invariantOrbitSum_of_connected h (connected_at S x hf) c a

end Langlands.Stabilization.Geometric.Descent.TrivialQuotient
