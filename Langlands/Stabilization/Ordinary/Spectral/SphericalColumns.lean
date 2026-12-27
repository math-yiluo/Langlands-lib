import Langlands.Stabilization.Ordinary.Spectral.CoefficientElimination
import Langlands.TraceFormula.Ordinary.DiscreteLabels

/-! Spherical pairs in the assembled discrete columns over all infinitesimal characters. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 95000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.TraceFormula.Ordinary Set
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters.Characters

open DiscretePowers

universe w u v k r z l
variable {F : Type} [Field F] [NumberField F] {J : Type u} {A : Diagram.{w,u} F J}
    {P : Parameters.{w,u,v} A} (C : Characters.{w,u,v,k} P) (i : J) (t : ℝ)

abbrev Coordinates := Σ ν, (C.rep i t ν).Index

def locate : (A.site i).data.Support t ↪ C.Coordinates i t where
  toFun π := ⟨label (P.coord i) π,
    (C.rep i t _).loc ⟨π,(mem_fibre (P.coord i) π _).mpr rfl⟩⟩
  inj' := by
    intro π σ h
    let j : (Σ ν, P.AtLabel i t ν) ↪ C.Coordinates i t :=
      Function.Embedding.sigmaMap (Function.Embedding.refl (P.Ω i)) fun ν => (C.rep i t ν).loc
    have h' : (⟨label (P.coord i) π, π,(mem_fibre (P.coord i) π _).mpr rfl⟩ :
        Σ ν, P.AtLabel i t ν) = ⟨label (P.coord i) σ, σ,(mem_fibre (P.coord i) σ _).mpr rfl⟩ :=
      j.injective h
    exact congrArg (fun x : Σ ν, P.AtLabel i t ν => x.2.val) h'

def discrete (x : C.Coordinates i t) : ℂ := C.assembled x.2

/-- The comparison at each infinitesimal character. -/
def Cancelled : Prop :=
  ∀ ν (ρ : (C.rep i t ν).Index), C.assembled ρ = (C.rep i t ν).ordinary ρ

variable {C i t}

theorem Covers.cancelled {R : P.Radii} {B : ∀ i, A.Auxiliary i} {W : Finset (Place F)}
    (h : Covers.{w,u,v,z,l,r,k} C R B) (hc : C.Compatible) (ht : 0 ≤ t)
    (hd : DifferenceAbove R i t W) : C.Cancelled i t :=
  h.cancellation hc ht hd

namespace Cancelled

variable (h : C.Cancelled i t)
include h

theorem locate_eq (π : (A.site i).data.Support t) :
    C.discrete i t (C.locate i t π) = aDisc (A.site i).data ((A.site i).data.tag π) := by
  let ν := label (P.coord i) π
  let x : P.AtLabel i t ν := ⟨π,(mem_fibre (P.coord i) π _).mpr rfl⟩
  exact (h ν ((C.rep i t ν).loc x)).trans ((C.rep i t ν).ordinary_loc x)

theorem outside {x : C.Coordinates i t} (hx : x ∉ range (C.locate i t)) :
    C.discrete i t x = 0 := by
  rcases x with ⟨ν,ρ⟩
  rw [discrete, h]
  apply Extension.ordinary_outside
  change ρ ∉ range (C.rep i t ν).loc
  rintro ⟨⟨π,hπ⟩,rfl⟩
  obtain rfl := (mem_fibre (P.coord i) π ν).mp hπ
  exact hx ⟨π,rfl⟩

end Cancelled

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {D : DiscreteComponent.{w} F G} {L : D.A.Level}
    {Y Z : Type*}

/-- One component at a fixed level. On the ordinary support the indices
above each pair are exactly those coming from spherical classes. -/
structure SphericalPairs (C : Characters.{w,u,v,k} P) (i : J)
    (U : D.LocalLabels t L) (e : ↥U.disc ↪ Y) (f : U.Label ↪ Z) where
  slot : D.Spherical t L ↪ (A.site i).data.Support t
  coeff : ∀ σ, aDisc (A.site i).data ((A.site i).data.tag (slot σ)) = D.data.aDisc σ.val.val
  pairs : Y → Z → Set (C.Coordinates i t)
  ordinary : ∀ π y c, C.locate i t π ∈ pairs y c ↔
    ∃ σ, slot σ = π ∧ e (U.loc σ) = y ∧ f (U.outside σ) = c

namespace SphericalPairs

variable {U : D.LocalLabels t L} {e : ↥U.disc ↪ Y} {f : U.Label ↪ Z}
    (Q : C.SphericalPairs i U e f)

def pair (y : Y) (c : Z) : ℂ := ∑' x : ↥(Q.pairs y c), C.discrete i t x.val

theorem unique (σ : D.Spherical t L) (π : (A.site i).data.Support t)
    (hπ : C.locate i t π ∈ Q.pairs (e (U.loc σ)) (f (U.outside σ))) :
    π = Q.slot σ := by
  obtain ⟨τ,rfl,hi,ho⟩ := (Q.ordinary π _ _).mp hπ
  exact congrArg Q.slot (U.separates τ σ (congrArg Subtype.val (e.injective hi)) (f.injective ho))

variable (h : C.Cancelled i t)
include h

theorem pair_eq (σ : D.Spherical t L) :
    Q.pair (e (U.loc σ)) (f (U.outside σ)) = D.data.aDisc σ.val.val := by
  let x : ↥(Q.pairs (e (U.loc σ)) (f (U.outside σ))) :=
    ⟨C.locate i t (Q.slot σ), (Q.ordinary _ _ _).mpr ⟨σ,rfl,rfl,rfl⟩⟩
  rw [pair, tsum_eq_single x]
  · exact (h.locate_eq _).trans (Q.coeff σ)
  · intro y hy
    apply h.outside
    rintro ⟨π,he⟩
    have hp := y.property
    rw [← he] at hp
    exact hy (Subtype.ext (he.symm.trans (congrArg (C.locate i t) (Q.unique σ π hp))))

theorem support {y : Y} {c : Z} (hne : Q.pair y c ≠ 0) :
    ∃ σ, e (U.loc σ) = y ∧ f (U.outside σ) = c := by
  by_contra hn
  apply hne
  unfold pair
  refine (tsum_congr (g := fun _ => (0 : ℂ)) fun x => h.outside ?_).trans tsum_zero
  rintro ⟨π,he⟩
  have hx := x.property
  rw [← he] at hx
  obtain ⟨σ,_,hσ⟩ := (Q.ordinary π y c).mp hx
  exact hn ⟨σ,hσ⟩

theorem off {y : Y} (hy : y ∉ range e) (c : Z) : Q.pair y c = 0 := by
  by_contra hn
  obtain ⟨σ,hs,_⟩ := Q.support h hn
  exact hy ⟨_,hs⟩

def labels (ρ : U.disc) : U.Fibre ρ ↪ Z :=
  (⟨U.label ρ,U.label_injective ρ⟩ : U.Fibre ρ ↪ U.Label).trans f

theorem at_label (ρ : U.disc) (σ : U.Fibre ρ) :
    Q.pair (e ρ) (labels (f := f) ρ σ) = D.data.aDisc σ.val.val.val := by
  have he : U.loc σ.val = ρ := σ.property
  exact (congrArg (fun r => Q.pair (e r) (f (U.outside σ.val))) he.symm).trans
    (Q.pair_eq h σ.val)

theorem extra (ρ : U.disc) {c : Z} (hc : c ∉ range (labels (f := f) ρ)) :
    Q.pair (e ρ) c = 0 := by
  by_contra hn
  obtain ⟨σ,hσ,he⟩ := Q.support h hn
  exact hc ⟨⟨σ,e.injective hσ⟩,he⟩

theorem diagonal (ρ : U.disc) :
    ∑' c, Q.pair (e ρ) c = U.weighted ρ (fun _ => 1) := by
  rw [U.weighted_one, ← (labels (f := f) ρ).injective.tsum_eq
    (f := Q.pair (e ρ)) (fun {c} hc => by
      by_contra hn
      exact hc (Q.extra h ρ hn))]
  exact tsum_congr (Q.at_label h ρ)

end SphericalPairs
end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters.Characters
