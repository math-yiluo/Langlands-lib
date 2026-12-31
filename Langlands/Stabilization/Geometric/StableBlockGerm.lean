import Langlands.Stabilization.Geometric.StableBlockCut
import Langlands.Stabilization.Geometric.FullFibreAssembly

/-! # Evaluating a stable distribution through germs at finite places -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Filter Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj

universe u
namespace Langlands.Stabilization.Geometric.HaarFamily
open GeometricTests RegularOrbit LeviMeasuredPlaces GermTensor StableBlock

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ζ : W.Character} {K : ArchCompact W V} {P : HaarFamily W V}
    {hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V}
    {B : DistributionBasis ζ V (hecke ζ V hV ((centralHeight W).2.2.2 V) K)}
    (N : B.RegularNormalization) (hw : P.OnLifts N)

/-- The neighbourhood filter of the local projection of a semisimple block,
using stable clopen cuts at finite places only. -/
def nearBlock (P : HaarFamily W V) (p : ζ.Part V) (i : V) : Filter (P.Fibre i) where
  sets := {s | ∃ U, Around p i U ∧ ∀ r : P.Fibre i, r.point ∈ U → r ∈ s}
  univ_sets := ⟨_,Around.univ p i,fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨U,hU,h⟩ hs
    exact ⟨U,hU,fun r hr => hs (h r hr)⟩
  inter_sets := by
    rintro _ _ ⟨U,hU,h⟩ ⟨A,hA,k⟩
    exact ⟨U ∩ A,hU.inter hA,fun r hr => ⟨h r hr.1,k r hr.2⟩⟩

theorem mem_nearBlock (p : ζ.Part V) (i : V) (s : Set (P.Fibre i)) :
    s ∈ P.nearBlock p i ↔ ∃ U, Around p i U ∧ ∀ r : P.Fibre i, r.point ∈ U → r ∈ s := Iff.rfl

/-- The form attached to an actual stable basis vector on the stable Hecke quotient. -/
def stableForm (b : ↥B.Δ) : stableTarget B →ₗ[ℂ] ℂ :=
  B.stablyNull.liftQ (B.endoscopic b.val) b.property

variable (b : ↥B.Δ)

include hw in
theorem stableForm_zero (x : stableTarget B)
    (hx : ∀ᶠ r in Filter.pi (P.nearBlock b.val.1), JointFibre ζ r → fibreReading N P x r = 0) :
    stableForm b x = 0 := by
  obtain ⟨S,t,ht,hs⟩ := Filter.mem_pi'.mp hx
  choose U hU hu using fun i => (mem_nearBlock _ i _).mp (ht i)
  obtain ⟨f,rfl⟩ := B.stablyNull.mkQ_surjective x
  obtain ⟨g,hg,hδ⟩ := cut_places (D := B) U hU f S
  have hn : g ∈ B.stablyNull := by
    rw [N.kernel,B.mem_regularStableKernel]
    intro δ
    obtain ⟨c,hc⟩ := δ.nonempty
    let a : ↥δ.orbits := ⟨c,hc⟩
    choose r hr using fun i => P.fibre_of_occurs (P.regularImages N hw) hV ((N.lifts δ).occurs a i)
    have ho (i : V) : Occurs δ i (r i).point := by rw [hr]; exact (N.lifts δ).occurs a i
    rw [hδ δ _ ho]
    split_ifs with h
    · have he : fibreReading N P (B.stablyNull.mkQ f) r = 0 :=
        hs (show r ∈ Set.pi (↑S) t from fun i hi => hu i _ (h i hi)) ⟨δ,ho⟩
      rw [fibreReading_apply r N ho] at he
      change (_ : ℂ)⁻¹ * (_ : ℂ) * ((basisScale N δ : ℂ) * B.regularStableSum δ f) = 0 at he
      exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
        (mul_ne_zero (inv_ne_zero (Units.ne_zero _)) (Units.ne_zero _)))).resolve_left (Units.ne_zero _)
    · rfl
  change (B.B b.val.1 b.val.2).val f = 0
  rw [← hg (B.B b.val.1 b.val.2)]
  exact b.property hn

variable (frame : V → HaarFrame.{u}) (hζ : ζ.IsUnitary)
    (l : GlobalLeviEmbedding M G) (s : Finset V)
    (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V) (c : l.Center Z W)

/-- The prescribed stable basis form after restriction of the Levi test. -/
def leviForm (hw : P.OnLifts N) : P.LeviQ K frame hζ l s →ₗ[ℂ] ℂ :=
  (stableForm b).comp (restrictLevi frame hζ l s hp c N hw)

theorem leviForm_zero (x : P.LeviQ K frame hζ l s)
    (hx : ∀ᶠ r in Filter.pi (P.nearBlock b.val.1),
      (fibrePoint r).2 ∈ W.domain V (fibrePoint r).1 → leviRead frame hζ l s K P x r = 0) :
    leviForm N b frame hζ l s hp c hw x = 0 := by
  apply stableForm_zero N hw b
  filter_upwards [hx] with r hr hj
  rw [fibreReading_restrict r N hw frame hζ l s hp c hj]
  exact hr ((jointFibre_iff_height ζ hV r).mp hj)

/-- Even for a singular stable basis vector the evaluation factors through
the product germ of the full local measured stable sums. -/
theorem leviForm_factor :
    ∃ d : Germ (Filter.pi (P.nearBlock b.val.1)) ℂ →ₗ[ℂ] ℂ, ∀ x : P.LeviQ K frame hζ l s,
      d (toGerm _ (leviRead frame hζ l s K P x)) = leviForm N b frame hζ l s hp c hw x := by
  let a := (toGerm (Filter.pi (P.nearBlock b.val.1))).comp (leviRead frame hζ l s K P)
  have h : leviForm N b frame hζ l s hp c hw ∈ LinearMap.range a.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
    intro x hx
    have he : toGerm (Filter.pi (P.nearBlock b.val.1)) (leviRead frame hζ l s K P x) =
        toGerm (Filter.pi (P.nearBlock b.val.1)) 0 := hx
    apply leviForm_zero
    exact (Germ.coe_eq.mp he).mono fun _ hr _ => hr
  obtain ⟨d,hd⟩ := h
  exact ⟨d,fun x => LinearMap.congr_fun hd x⟩

end Langlands.Stabilization.Geometric.HaarFamily
