import Langlands.Endoscopy.TwistedAubert.OrbitExchange
import Langlands.Representation.Geometric.CosetOrbitHomeomorph

/-! # Compact open patches in a projected support orbit -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.OrbitExchange
open Geometric Induction Filter
open scoped Classical

universe u
variable {G : Type u} [Group G] {P Q M H : Subgroup G} {k : ℕ}

/-- The patch of a coarse flag swept out by a subgroup on the right. -/
def patch (M H : Subgroup G) (g : G) : Set (LeftQuotient M) :=
  (fun h : G => quotientMap M (g * h)) '' H

theorem mem_patch (M H : Subgroup G) (g : G) : quotientMap M g ∈ patch M H g :=
  ⟨1, H.one_mem, by simp⟩

theorem patch_mul (M : Subgroup G) (g : G) {h : G} (hh : h ∈ H) :
    patch M H (g * h) = patch M H g := by
  ext y
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨h * a,H.mul_mem hh ha,by simp [mul_assoc]⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨h⁻¹ * a,H.mul_mem (H.inv_mem hh) ha,by simp [mul_assoc]⟩

theorem patch_eq_of_mem {g a : G} (ha : quotientMap M a ∈ patch M H g) :
    patch M H a = patch M H g := by
  obtain ⟨h,hh,he⟩ := ha
  rw [← patch_mul M g hh]
  apply congrArg (fun f : G → LeftQuotient M => f '' H)
  funext b
  exact congrArg (quotientRight M b) he.symm

theorem patch_subset_orbit (M : Subgroup G) (h : H ≤ Q) (w : G) (q : Q) :
    patch M H (w⁻¹ * q.val) ⊆ cosetOrbit M Q w := by
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨q * ⟨a,h ha⟩,by simp [mul_assoc]⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem patch_compact (hH : IsCompact (H : Set G)) (M : Subgroup G) (g : G) :
    IsCompact (patch M H g) :=
  hH.image ((QuotientIntegration.leftQuotient_isOpenQuotientMap M).continuous.comp
    (continuous_const.mul continuous_id))

private theorem patch_open (ho : IsOpen (Q.subtype ⁻¹' (H : Set G))) (M : Subgroup G)
    (f : G → Set (LeftQuotient M)) (hf : ∀ g h, h ∈ H → f (g*h) = f g)
    (g : G) (A : Set (LeftQuotient M)) :
    IsOpen {q : Q | f (g * q.val) = A} := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  refine Filter.mem_of_superset ((ho.preimage (continuous_const.mul continuous_id)).mem_nhds
    (x := q) (show q⁻¹ * q ∈ Q.subtype ⁻¹' (H : Set G) by simp)) ?_
  intro r hr
  change f (g * r.val) = A
  rw [← show f (g * q.val) = A from hq, ← hf (g * q.val) _ hr]
  simp [mul_assoc]

/-- A sequence of finite sets of patches eventually covers every point of the
orbit. Working with sets as indices removes repetitions. -/
theorem finite_patches [SigmaCompactSpace G] (hQ : IsClosed (Q : Set G))
    (ho : IsOpen (Q.subtype ⁻¹' (H : Set G))) (M : Subgroup G) (w : G) :
    ∃ S : ℕ → Finset (Set (LeftQuotient M)),
      (∀ j A, A ∈ S j → ∃ q : Q, A = patch M H (w⁻¹ * q.val)) ∧
      ∀ g, quotientMap M g ∈ cosetOrbit M Q w → ∀ᶠ j in atTop, patch M H g ∈ S j := by
  let : SigmaCompactSpace Q := hQ.sigmaCompactSpace
  let f := fun q : Q => patch M H (w⁻¹ * q.val)
  let U := fun q : Q => {r : Q | f r = f q}
  have hU (q : Q) : IsOpen (U q) :=
    patch_open ho M (patch M H) (fun g _ hh => patch_mul M g hh) _ (f q)
  choose s hs using fun j => (isCompact_compactCovering Q j).elim_finite_subcover U hU
    (fun q _ => Set.mem_iUnion.mpr ⟨q,rfl⟩)
  refine ⟨fun j => ((Finset.range (j+1)).biUnion s).image f, ?_, ?_⟩
  · intro j A ha
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨q,rfl⟩
  · rintro g ⟨q,hq⟩
    have he : patch M H g = f q := patch_eq_of_mem (hq ▸ mem_patch M H (w⁻¹ * q.val))
    obtain ⟨i,hi⟩ := exists_mem_compactCovering q
    obtain ⟨r,hr,he'⟩ := Set.mem_iUnion₂.mp (hs i hi)
    filter_upwards [eventually_ge_atTop i] with j hj
    exact Finset.mem_image.mpr ⟨r,Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),hr⟩,(he.trans he').symm⟩

private def flagProjection (φ : G →* G) (hφ : ∀ g ∈ P, φ g ∈ M) :
    LeftQuotient P → LeftQuotient M :=
  Quotient.map' φ (by
    intro a b hab
    apply QuotientGroup.rightRel_apply.mpr
    rw [← map_inv,← map_mul]
    exact hφ _ (QuotientGroup.rightRel_apply.mp hab))

/-- Outside a compact forbidden set disjoint from the patch, all lifts lie
in the upper step and every lift in the new orbit lies over the patch. -/
theorem avoid_patch [LocallyCompactSpace G] [SigmaCompactSpace G] [CompactSpace (LeftQuotient P)]
    (s : OrderedDoubleCosets P Q k) (i : Fin k) (hP : IsClosed (P : Set G))
    (hQ : IsClosed (Q : Set G)) (ho : IsOpen (Q.subtype ⁻¹' (H : Set G)))
    (φ : G →* G) (hc : Continuous φ) (hφ : ∀ g ∈ P, φ g ∈ M) (hh : ∀ g ∈ H, φ g ∈ H)
    (b : G) (hs : ∀ g, quotientMap M (φ g) ∈ patch M H b →
      quotientMap P g ∈ cosetOrbit P Q (s.representative i)) :
    ∃ K : Set (LeftQuotient M), IsCompact K ∧ Disjoint (patch M H b) K ∧
      ∀ g, quotientMap M (φ g) ∉ K → quotientMap P g ∈ s.initialOrbits i.succ ∧
        (quotientMap P g ∈ cosetOrbit P Q (s.representative i) →
          quotientMap M (φ g) ∈ patch M H b) := by
  let w := s.representative i
  let F := flagProjection φ hφ
  have hF : Continuous F := by
    rw [← (QuotientIntegration.leftQuotient_isOpenQuotientMap P).continuous_comp_iff]
    exact (QuotientIntegration.leftQuotient_isOpenQuotientMap M).continuous.comp hc
  let A := patch M H b
  let V := {x : cosetOrbit P Q w | F x.val ∈ A}
  have hv : IsOpen V := by
    let f := fun g => patch M H (φ g)
    have op := patch_open ho M f (fun g h h' => by
      dsimp [f]; rw [map_mul,patch_mul M _ (hh _ h')]) w⁻¹ A
    have eq : V = cosetOrbitMap P Q w '' {q : Q | f (w⁻¹ * q.val) = A} := by
      ext x
      constructor
      · rintro hx
        obtain ⟨_,q,rfl⟩ := x
        exact ⟨q,patch_eq_of_mem hx,rfl⟩
      · rintro ⟨q,hq,rfl⟩
        change quotientMap M (φ (w⁻¹ * q.val)) ∈ A
        rw [← show f (w⁻¹ * q.val) = A from hq]
        exact mem_patch _ _ _
    rw [eq]
    exact isOpenMap_cosetOrbitMap P Q w hP hQ (s.cosetOrbit_isLocallyClosed i) _ op
  obtain ⟨U,hu,he⟩ := isOpen_induced_iff.mp hv
  have hU (g : G) (hg : quotientMap P g ∈ cosetOrbit P Q w) :
      quotientMap P g ∈ U ↔ quotientMap M (φ g) ∈ A :=
    Set.ext_iff.mp he ⟨_,hg⟩
  let B := s.initialOrbits i.succ ∩ U
  have hB : IsOpen B := (s.initial_open _).inter hu
  refine ⟨F '' Bᶜ,hB.isClosed_compl.isCompact.image hF,Set.disjoint_left.mpr ?_,?_⟩
  · rintro _ ha ⟨x,hx,rfl⟩
    induction x using Quotient.inductionOn with
    | h g =>
      have hg := hs g ha
      exact hx ⟨s.cosetOrbit_subset_initialOrbits_succ i hg,(hU g hg).mpr ha⟩
  · intro g hg
    have hm : quotientMap P g ∈ B := by
      by_contra hn
      exact hg ⟨_,hn,rfl⟩
    exact ⟨hm.1,fun h => (hU g h).mp hm.2⟩

end Langlands.Endoscopy.TwistedAubert.OrbitExchange
