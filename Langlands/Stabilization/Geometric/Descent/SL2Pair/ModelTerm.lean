import Langlands.Stabilization.Geometric.Descent.SL2Pair.IsolatedOrbits
import Langlands.Stabilization.Geometric.Descent.SL2Pair.ModelLabels
import Langlands.Stabilization.Geometric.Descent.EndoscopicSum
import Langlands.Stabilization.Geometric.Descent.JordanFactor

/-! # The rational descent term for the explicit global centralizer -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open Langlands.GroupScheme.GaloisPointComparison Langlands.Global.AdelicGroupPoints
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

namespace TrivialQuotient

variable {F : Type u} [Field F] [NumberField F] {G H : GlobalKGroup F}
    {i : G.Index} {l : H.Index} (s : (G.component i).points)
    {f : (H.component l).G ⟶ (G.component i).G}
    (hf : ((G.component i).G.pointCentralizer s).IsRepresentedBy f)

theorem image_id : rationalPoints.map ((globalExtension G).map i) s = s := by
  change rationalPoints.map (𝟙 _) s = s
  rw [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]

include hf in
theorem exists_descendant :
    ∃ E : GlobalDescendant (globalExtension G) (i := i) s H l, E.inclusion = f := by
  let h := (G.component i).reductive
  let x := rationalPoints.map ((globalExtension G).map i) s
  have hr : (SubgroupFunctor.range (descendantι h x (𝟙 _))).IsRepresentedBy f := by
    rw [show x = s from image_id s]
    exact represents_descendant (G := G) (H := H) (i := i) (j := l) s hf
  have hd : (SubgroupFunctor.range (descendantι h x (𝟙 _))).IsRepresentedBy
      (descendantι h x (𝟙 _)) := ⟨(descendantι_closed _ _ _).mono_overHom, rfl⟩
  exact ⟨⟨hr.isoOfIsRepresentedBy hd⟩, hr.isoOfIsRepresentedBy_hom_comp hd⟩

end TrivialQuotient

namespace GlobalDescendant

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q}
    {χ : q.globalKernel.Character} {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {e : A.Γ} {K : ∀ i, Levels (G.component i).G} {a : RationalFibre q (A.semisimple e)}
    (p : RationalFibre.BoundedRep K a) {l : H.Index}
    (E : GlobalDescendant q p.s H l)
    {x : Q.ComponentPoints S (q.indicesAt S (G.indices S p.i))}
    {d : LocalDescendant q x (H.indices S l)}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {U : GeometricTests ζ S}
    {D : DistributionBasis ζ S U} {J : JordanSlice d χ ζ}

/-- Use a slice given at a tuple identified with the projection of the
rational point. The input on the local maps is stated before reindexing. -/
theorem term_of_slice (C : CoefficientFamilies.{u,v,w,r} D)
    (hl : J.s.val = G.rationalAt S p.i p.s)
    (hz : Z.embed l ≫ E.inclusion = J.center.hom ≫ q.globalKernel.embed p.i)
    (hm : ∀ v : S, ((H.localization v.val).component l).iso.hom ≫ d.map v =
      (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v.val))).map E.inclusion ≫
        ((G.localization v.val).component p.i).iso.hom)
    (hs : e.2 ∈ J.OrdinaryLabels A e.1)
    (h : ConjugationCompatible (d.testValues U) (D.invariantUnipAt (H.indices S l)))
    (R : J.GermTransport A D .ordinary) (hb : R.BasisOn (J.ordinaryFamily A e.1))
    (hc : ConnectedSpace (fullCentralizer (Q.component (q.index p.i)).reductive
      (rationalPoints.map (q.map p.i) p.s)).group.X.left)
    (b : ↥(D.ΓunipAt (H.indices S l))) (he : A.invariant e = R.ordinary b) :
    ∃ X : InvariantTerm.{u,v,w,r} (q := q) A e,
      X.AtRep p ∧ X.fibre = a ∧ X.problem = ⟨H, Z, ζ, S, U, D, C⟩ ∧
      X.value = C.aEll b.val ∧ X.endoscopicValue = C.aEndEll b.val := by
  have hx : x = q.quotientAt S p.i p.s :=
    J.projects.symm.trans (congrArg (q.pointsAt S (G.indices S p.i)) hl)
  subst x
  let X : InvariantTerm.{u,v,w,r} (q := q) A e :=
    ⟨p.i, p.s, p.semisimple, H, l, E, Z, ζ, U, D, C, d, J, ⟨hz, hm⟩, hl, hs, h, R, hb⟩
  have hp : X.AtRep p := rfl
  exact ⟨X, hp, hp.spec.1, rfl, X.value_of_connected hc b he, X.endoscopicValue_of_connected hc b he⟩

end GlobalDescendant

namespace SL2Pair

attribute [local instance 2000] AtPlace.algebra

variable (hc : CentralizerStatement) (h : Hilbert90Statement.{0})
    (hr : RestrictedProductStatement.{0}) (S : Finset (Place ℚ))
    (hj : JordanStatement.{0}) (hS : essentialPlaces ℚ ⊆ S)

local notation "G₀" => globalGroup ℚ h hr
local notation "H₀" => modelGlobal hc h hr
local notation "q₀" => TrivialQuotient.globalExtension (globalGroup ℚ h hr)
local notation "J₀" => modelSlice hc h hr S hj
local notation "p₀" => quarterTurnOrbit h hr S hj hS

def globalModelDescendant : GlobalDescendant (q₀) (i := ()) (c ℚ) (H₀) () :=
  (TrivialQuotient.exists_descendant (G := G₀) (H := H₀) (i := ()) (l := ())
    (c ℚ) hc.2.2.2.1).choose

local notation "E₀" => globalModelDescendant hc h hr

theorem globalModel_inclusion : (E₀).inclusion = modelι ℚ :=
  (TrivialQuotient.exists_descendant (G := G₀) (H := H₀) (i := ()) (l := ())
    (c ℚ) hc.2.2.2.1).choose_spec

theorem globalModel_levels : (E₀).levels (splitLevels ℚ) 1 = modelLevels := by
  funext v
  ext y
  rw [GlobalDescendant.mem_levels, map_one, one_mul, inv_one, mul_one, globalModel_inclusion]
  rfl

theorem globalModel_factor : (E₀).factor (p₀).pair = modelShear ℚ := by
  rw [GlobalDescendant.factor_eq_iff, globalModel_inclusion]
  change gamma ℚ = c ℚ * rationalPoints.map (modelι ℚ) (modelShear ℚ)
  rw [modelι_shear]
  exact (hj ℚ).2.1.symm

theorem globalModel_localizes (v : S) :
    (((H₀).localization v.val).component ()).iso.hom ≫ (modelDescendant hc h hr S).map v =
      (GroupScheme.baseChange (algebraBaseMap ℚ (AtPlace ℚ v.val))).map (E₀).inclusion ≫
        (((G₀).localization v.val).component ()).iso.hom := by
  rw [globalModel_inclusion, ← modelEmbedding_eq hc h hr]
  simp only [modelDescendant, shearDescendant, TrivialQuotient.localDescendant,
    ComponentLocalization.mapHom, Iso.hom_inv_id_assoc]

variable {T : GeometricTests (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S}
    {U : GeometricTests (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S}
    (D : DistributionBasis (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S T)
    (E : DistributionBasis (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S U)

local notation "γ₀" => D.orbital (RationalOrbit.orbitalClass (quarterTurnOrbit h hr S hj hS))
local notation "l₀" => modelLabel hc h hr S hj hS E
local notation "a₀" => quarterTurnFibre hc h hr S hj hS D

def quarterTurnBounded : RationalFibre.BoundedRep (fun _ => splitLevels ℚ) (a₀) where
  i := ()
  s := c ℚ
  semisimple := (gamma_jordan ℚ hj).1
  represents := congrArg (fun z : RationalSS (component ℚ) =>
      (⟨(), z⟩ : RationalClasses (G₀).toMultipleGroup))
    (Subtype.ext (congrArg ConjClasses.mk
      (TrivialQuotient.image_id (G := G₀) (i := ()) (c ℚ)).symm))
  bounded := bounded_c ℚ S (fun w => hS (infinite_mem_essentialPlaces ℚ w))
  elliptic := elliptic_c _ hc
  g := 1
  conjugates := conjugates_one ℚ S

theorem model_term (C : CoefficientFamilies.{0,v,w,r} E)
    (ha : ConjugationCompatible ((modelDescendant hc h hr S).testValues U)
      (E.invariantUnipAt ((H₀).indices S ())))
    (R : (J₀).GermTransport D E .ordinary) (hb : R.BasisOn ((J₀).ordinaryFamily D (γ₀).1))
    (he : D.invariant (γ₀) = R.ordinary (l₀)) :
    ∃ X : InvariantTerm.{0,v,w,r} (q := q₀) D (γ₀),
      X.AtRep (quarterTurnBounded hc h hr S hj hS D) ∧ X.fibre = (a₀) ∧
      X.problem = ⟨H₀, _, _, S, U, E, C⟩ ∧ X.value = C.aEll (l₀).val ∧
      X.endoscopicValue = C.aEndEll (l₀).val := by
  have hconn : ConnectedSpace (fullCentralizer (component ℚ).reductive
      (rationalPoints.map ((q₀).map ()) (c ℚ))).group.X.left := by
    rw [TrivialQuotient.image_id]
    exact (hc.2.2.2.2.2 (component ℚ).reductive).1.connectedSpace
  exact GlobalDescendant.term_of_slice (q := q₀) (χ := TrivialQuotient.globalCharacter (G₀))
    (A := D) (e := γ₀) (H := H₀) (l := ()) (J := J₀) (D := E)
    (quarterTurnBounded hc h hr S hj hS D) (E₀) C rfl (TrivialQuotient.hom_ext _ _)
    (globalModel_localizes hc h hr S) (quarterTurnLabel hc h hr S hj hS D).property
    ha R hb hconn (l₀) he

end SL2Pair
end Langlands.Stabilization.Geometric.Descent
