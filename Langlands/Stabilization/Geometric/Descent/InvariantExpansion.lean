import Langlands.Stabilization.Geometric.Descent.InvariantSelection

/-! # Rational classes of the central projection and their semisimple fibres -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G}

abbrev RationalPairs (G : GlobalKGroup F) := Σ i, Σ s, RationalPair G i s

/-- Simultaneous equivalence modulo central units, allowing different semisimple lifts. -/
inductive SameRationalClass (q : GlobalCentralExtension G Q) (S : Finset (Place F))
    (K : ∀ i, Levels (G.component i).G) : RationalPairs G → RationalPairs G → Prop where
  | of_conj {i : G.Index} {s s' : (G.component i).points}
      {p : RationalPair G i s} {p' : RationalPair G i s'}
      (z : rationalPoints q.kernel.Z.toGrp) (hz : z ∈ centralUnits S (q.kernel.embed i) (K i))
      (g : (G.component i).points) (hg : g⁻¹ * s' * g = rationalPoints.map (q.kernel.embed i) z * s)
      (t : G.ComponentPoints S (G.indices S i)) (ht : RationalPair.InNeutral S G i s' t)
      (hu : MulAut.conj (t * G.rationalAt S i g) (p.unipotentAt S) = p'.unipotentAt S) :
      SameRationalClass q S K ⟨i, s, p⟩ ⟨i, s', p'⟩

theorem sameRationalClass_iff {i : G.Index} {s : (G.component i).points}
    {p p' : RationalPair G i s} :
    SameRationalClass q S K ⟨i, s, p⟩ ⟨i, s, p'⟩ ↔
      ∃ z ∈ centralUnits S (q.kernel.embed i) (K i), p.Equivalent S q.kernel z p' := by
  constructor
  · rintro ⟨z, hz, g, hg, t, ht, hu⟩
    exact ⟨z, hz, g, hg, t, ht, hu⟩
  · rintro ⟨z, hz, g, hg, t, ht, hu⟩
    exact .of_conj z hz g hg t ht hu

/-- Semisimple class in the quotient before imposing a localization constraint. -/
def RationalPairs.project (q : GlobalCentralExtension G Q) (p : RationalPairs G) :
    RationalClasses Q.toMultipleGroup :=
  ⟨q.index p.1, RationalSS.ofPoint (rationalPoints.map (q.map p.1) p.2.1)
    (p.2.2.jordan.1.map (q.map p.1))⟩

theorem SameRationalClass.project_eq {p p' : RationalPairs G} (h : SameRationalClass q S K p p') :
    p.project q = p'.project q := by
  cases h with
  | @of_conj i s s' a a' z hz g hg t ht hu =>
    apply congrArg (Sigma.mk (q.index i))
    apply Subtype.ext
    apply ConjClasses.mk_eq_mk_iff_isConj.mpr
    apply IsConj.symm
    apply ((q.toCentralExtension.componentQuotient i).same_class_iff s' s).mpr
    exact ⟨z, isConj_iff.mpr ⟨g⁻¹, by rw [inv_inv, hg]⟩⟩

/-- Representatives for the sum at an ambient label in (2.6). -/
structure InvariantExpansion (A : DistributionBasis χ S T) (e : A.Γ)
    (K : ∀ i, Levels (G.component i).G) where
  I : Type u
  [finite : Fintype I]
  row : I → InvariantRow A
  label : ∀ j, (row j).label = e
  meets : ∀ j, (row j).rep.pair.Meets S (K (row j).rep.i)
  unique : ∀ j j', SameRationalClass q S K (row j).key (row j').key → j = j'
  covers : ∀ p : RationalOrbit χ S, A.orbital p.orbitalClass = e → p.pair.Meets S (K p.i) →
    ∃ j, SameRationalClass q S K (row j).key ⟨p.i, p.s, p.pair⟩

namespace InvariantExpansion

attribute [instance] finite

variable (Y : InvariantExpansion A e K)

def index (j : Y.I) : RationalFibre q (A.semisimple e) := (Y.row j).fibre (Y.label j)

def Projects (C : CoefficientFamilies.{u,v,w,r} A) : Prop :=
  C.aEll e = ∑ j, (Y.row j).mass K

variable {X : InvariantTerm.{u,v,w,r} A e} (W : X.Rows K)

/-- Representatives above this class have been chosen among the specified
rational products, with the same raw coefficients and measures. -/
def Uses : Prop := ∀ j, Y.index j = X.fibre → ∃ b, W.row b = Y.row j

theorem covers_row (b : W.B) (hb : (W.row b).label = e)
    (hm : (W.pair b).Meets S (K X.i)) :
    ∃ j, Y.index j = X.fibre ∧ SameRationalClass q S K (Y.row j).key ⟨X.i, X.s, W.pair b⟩ := by
  have he := (W.raw b).fixed
  have h : (W.row b).rep.pair.Meets S (K (W.row b).rep.i) := by
    change (W.row b).key.2.2.Meets S (K (W.row b).key.1)
    rw [he]
    exact hm
  obtain ⟨j, hj⟩ := Y.covers (W.row b).rep hb h
  change SameRationalClass q S K (Y.row j).key (W.row b).key at hj
  rw [he] at hj
  exact ⟨j, Subtype.ext hj.project_eq, hj⟩

theorem selection_of_uses (h : Y.Uses W) :
    ∃ L, W.Selection L ∧ ∀ f : InvariantRow A → ℂ,
      (∑ j with Y.index j = X.fibre, f (Y.row j)) = ∑ b ∈ L, f (W.row b) := by
  let I := Finset.univ.filter fun j => Y.index j = X.fibre
  choose b hb using fun j : ↥I => h j.val (Finset.mem_filter.mp j.property).2
  have he (j : ↥I) : (Y.row j.val).key = ⟨X.i, X.s, W.pair (b j)⟩ := by
    rw [← hb j]
    exact (W.raw (b j)).fixed
  have hi (j m : ↥I) (z) (hz : z ∈ centralUnits S (q.kernel.embed X.i) (K X.i))
      (hjm : (W.pair (b j)).Equivalent S q.kernel z (W.pair (b m))) : j = m := by
    apply Subtype.ext
    apply Y.unique
    rw [he, he]
    exact sameRationalClass_iff.mpr ⟨z, hz, hjm⟩
  refine ⟨I.attach.image b, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    refine ⟨(hb j) ▸ ?_, ?_⟩
    · exact Y.label j.val
    · have hm := Y.meets j.val
      change (Y.row j.val).key.2.2.Meets S (K (Y.row j.val).key.1) at hm
      rw [he] at hm
      exact hm
  · intro a ha c hc z hz hac
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hc
    exact congrArg b (hi j m z hz hac)
  · intro a ha hm
    obtain ⟨j, hj, hj'⟩ := Y.covers_row W a ha hm
    let j' : ↥I := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    refine ⟨b j', Finset.mem_image_of_mem _ (Finset.mem_attach _ _), ?_⟩
    rw [← show j'.val = j from rfl, he] at hj'
    exact sameRationalClass_iff.mp hj'
  · intro f
    change (∑ j ∈ I, f (Y.row j)) = _
    rw [← Finset.sum_attach, Finset.sum_image]
    · exact Finset.sum_congr rfl fun j _ => congrArg f (hb j).symm
    · intro j _ m _ hjm
      apply Subtype.ext
      apply Y.unique
      rw [he, he, hjm]
      exact sameRationalClass_iff.mpr ⟨1, Subgroup.one_mem _, 1, by simp, 1,
        fun _ => ⟨1, map_one _⟩, by simp⟩

end InvariantExpansion
end Langlands.Stabilization.Geometric.Descent
