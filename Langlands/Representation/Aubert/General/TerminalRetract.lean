import Langlands.Representation.Aubert.TerminalDegreeTransport
import Langlands.Representation.Aubert.General.SharpAction
import Langlands.Representation.Aubert.General.BlockFunctor
import Langlands.Representation.Classification.SupercuspidalSupport
import Langlands.Representation.Category.Abelian

/-! # Terminal quotients of summands in a complex with concentrated homology -/

noncomputable section
open CategoryTheory
universe uI uG uV
namespace Langlands

namespace SmoothRep

/-- If a component vanishes then every subquotient in that component vanishes. -/
theorem subsingleton_of_blockObject_subsingleton
    {G : Type uG} [Group G] [TopologicalSpace G] {I : Type uI} [DecidableEq I]
    {P : I → ObjectProperty (SmoothRep.{0,uG,uV} ℂ G)}
    (hP : Renard.IsCategoryDecomposition P) (i : I)
    {X Y : SmoothRep.{0,uG,uV} ℂ G} (hY : P i Y) (hs : IsSubquotient Y X)
    (hz : Subsingleton (blockObject hP i X)) : Subsingleton Y := by
  obtain ⟨Z,f,g,hf,hg⟩ := isSubquotient_iff_exists.mp hs
  have : Mono f := (mono_iff_injective f).mpr hf
  have : Epi g := (epi_iff_surjective g).mpr hg
  have hX : (centralProjector hP i).app X = 0 := by
    rw [← blockProj_in, show blockProj hP i X = 0 from by ext; exact Subsingleton.elim _ _,
      Limits.zero_comp]
  have hZ : (centralProjector hP i).app Z = 0 := by
    apply (cancel_mono f).mp
    rw [← (centralProjector hP i).naturality f, hX, Limits.comp_zero, Limits.zero_comp]
  have h : 𝟙 Y = 0 := by
    apply (cancel_epi g).mp
    rw [← centralProjector_app_of_mem hP i Y hY, (centralProjector hP i).naturality g,
      hZ, Limits.zero_comp, Limits.comp_zero]
  have e (y : Y) : y = 0 := congrArg (fun a => hom a y) h
  exact ⟨fun x y => (e x).trans (e y).symm⟩

end SmoothRep
namespace Aubert.General

variable {ι : Type uI} [LinearOrder ι] [Fintype ι]
    {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G]
    (P M U : Finset ι → Subgroup G)
    (h : ∀ s, IsSemidirectDecomposition (P s) (M s) (U s))
    (hc : ∀ s, IsClosed (U s : Set G))
    (hδ : ∀ s, IsUnimodularModulus (U s) (hc s))

namespace Complex
variable (hP : Antitone P) (hU : Monotone U)
    {X Y : SmoothRep.{0,uG,max uG uV} ℂ G}
local notation "F" => degreeMap P M U h hc hδ hP hU
local notation "bd" => boundary P M U h hc hδ hP hU
local notation "D" => diagram P M U h hc hδ hP hU

/-- In a degree away from the homology of `X`, a summand `Y` ending there
has zero terminal quotient. -/
theorem terminal_subsingleton_of_retract (f : Y ⟶ X) (g : X ⟶ Y) (e : f ≫ g = 𝟙 Y)
    {m d : ℕ} (hd : d ≠ m) (hx : (D X).HomologyConcentratedAt m)
    (hy : Subsingleton (Degree P M U h hc Y (d+1))) :
    Subsingleton (terminalObject P M U h hc hδ hP hU Y d) := by
  have hb (x : Degree P M U h hc Y d) : x ∈ bd Y d := by
    have hz : differential P M U h hc hδ hP hU Y d x = 0 := hy.elim _ _
    have hf : F f d x ∈ (D X).incomingImage d := by
      apply hx d hd
      exact (degreeMap_differential_apply P M U h hc hδ hP hU f d x).symm.trans
        (by rw [hz, map_zero]; rfl)
    have hb' : F f d x ∈ bd X d := by cases d <;> exact hf
    have hg : F g d (F f d x) ∈ bd Y d := boundary_map_le P M U h hc hδ hP hU g d hb'
    have he : F g d (F f d x) = x := by
      change ((F g d).comp (F f d)) x = x
      rw [← degreeMap_comp, e, degreeMap_id]
      rfl
    rwa [he] at hg
  have hz (y : terminalObject P M U h hc hδ hP hU Y d) : y = 0 := by
    obtain ⟨x,rfl⟩ := terminalProjection_surjective P M U h hc hδ hP hU Y d y
    change x ∈ (terminalProjection P M U h hc hδ hP hU Y d).toLinearMap.ker
    rw [terminalProjection_ker]
    exact hb x
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

end Complex
namespace StandardComplex
variable (hP : Monotone P) (hU : Antitone U)

/-- Standard complex as a cut diagram indexed by the roots removed. -/
abbrev cutDiagram (X : SmoothRep.{0,uG,max uG uV} ℂ G) :=
  Complex.diagram (removedFamily P) (removedFamily M) (removedFamily U)
    (fun s => h (Finset.univ \ s)) (fun s => hc (Finset.univ \ s))
    (fun s => hδ (Finset.univ \ s)) (removedFamily_antitone hP) (removedFamily_monotone hU) X

/-- Vanishing of Jacquet modules for smaller Levi indices bounds the complex. -/
theorem degree_subsingleton_above (I : Finset ι) (X : SmoothRep.{0,uG,max uG uV} ℂ G)
    (hz : ∀ J : Finset ι, J.card < I.card →
      Subsingleton ((jacquetFunctor.{uG,max uG uV} (h J) (hc J)).obj X))
    (d : ℕ) (hd : Complex.terminalDegree I < d) :
    Subsingleton (degreeObject P M U h hc X d) := by
  constructor
  intro x y
  funext s
  let J := Finset.univ \ s.val
  have hJ : J.card < I.card := by
    have hs := s.property
    have hs' := s.val.card_le_univ
    unfold Complex.terminalDegree at hd
    unfold J
    rw [Finset.card_univ_sdiff]
    omega
  let A := (jacquetFunctor.{uG,max uG uV} (h J) (hc J)).obj X
  have : Subsingleton A := hz J hJ
  have ht : Subsingleton (Induction.SmoothFunctions (P J) (inducingRepresentation (h J) (hc J) A)) :=
    inferInstance
  exact ht.elim _ _

end StandardComplex
end Aubert.General
end Langlands
