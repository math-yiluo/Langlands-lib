import Langlands.Stabilization.Geometric.RegularClassAssembly
import Langlands.Stabilization.Geometric.LeviStableEpsilon

/-! Recombining tensor rows with different stable labels at different places. -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj

universe u w
namespace Langlands.Stabilization.Geometric.LeviMeasuredPlaces
open GeometricTests RegularOrbit

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ζ : W.Character} {K : ArchCompact W V}
    {D : LeviMeasuredPlaces.{u,w} ζ K} (h : D.CoversRegular)
    (r : ∀ i, (D.places.tests i).Index → ℂˣ)
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)

include h in
private theorem index_exists (i : V) (p : Set (M.localGroup i.val).toMultipleGroup.points)
    (hp : ∃ δ : ζ.RegularStableClass V, p ∈ factors δ i) :
    ∃ q, (⟨(D.argument i q).j, (D.argument i q).y⟩ :
      (M.localGroup i.val).toMultipleGroup.points) ∈ p := by
  obtain ⟨δ,hp⟩ := hp
  obtain ⟨A⟩ := D.choices δ h
  exact ⟨A.index i ⟨p,hp⟩,A.mem i ⟨p,hp⟩⟩

/-- Use a single measured index for each projected ordinary orbit,
independently of which global class supplied it. -/
def localChoices (h : D.CoversRegular) (δ : ζ.RegularStableClass V) : D.FactorChoice δ where
  index i b := (index_exists h i b.val ⟨δ,b.property⟩).choose
  mem i b := (index_exists h i b.val ⟨δ,b.property⟩).choose_spec

def localRatios (h : D.CoversRegular) (r : ∀ i, (D.places.tests i).Index → ℂˣ)
    (δ : ζ.RegularStableClass V) (i : V) (b : ↥(factors δ i)) : ℂˣ :=
  r i ((localChoices h δ).index i b)

abbrev localSum (h : D.CoversRegular) (r : ∀ i, (D.places.tests i).Index → ℂˣ) :=
  regularRows (localChoices h) (localRatios h r)

theorem localSum_eq (i : V) {δ ε : ζ.RegularStableClass V} (he : factors δ i = factors ε i) :
    localSum h r i δ = localSum h r i ε := by
  let e : ↥(factors δ i) ≃ ↥(factors ε i) :=
    ⟨fun b => ⟨b.val,he ▸ b.property⟩,fun b => ⟨b.val,he.symm ▸ b.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  unfold localSum regularRows FactorChoice.row
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

variable (t : V → ζ.RegularStableClass V)

include hV in
theorem meetsHeight_of_row
    (ht : D.RowInDomain (I := fun _ => ζ.RegularStableClass V) (localSum h r) t) :
    MeetsHeight t := by
  have hn (i : V) : Nonempty ↥(factors (t i) i) := by
    obtain ⟨c,hc⟩ := (t i).nonempty
    exact ⟨project (t i) ⟨c,hc⟩ i⟩
  let b := fun i => (hn i).some
  let q := fun i => (localChoices h (t i)).index i (b i)
  have hq := ht q (Fintype.mem_piFinset.mpr fun i =>
    ((localChoices h (t i)).mem_support hV (localRatios h r (t i)) i _).mpr ⟨b i,rfl⟩)
  exact ⟨⟨D.components q,D.tuple q⟩,hq,fun i => (localChoices h (t i)).represents i (b i)⟩

variable [Subsingleton M.Index]

include hV in
theorem row_meetsHeight_iff :
    D.RowInDomain (I := fun _ => ζ.RegularStableClass V) (localSum h r) t ↔ MeetsHeight t := by
  refine ⟨meetsHeight_of_row h r hV t,fun ht => ?_⟩
  let δ := recombine t hV ht
  have he : (fun i => localSum h r i (t i)) = fun i => localSum h r i δ :=
    funext fun i => localSum_eq h r i (recombine_factors hV t ht i).symm
  have hu := (regularRows_domain hV (localChoices h) (localRatios h r) δ).mpr
    (fun p => admissible_single hV δ p)
  intro q hq
  apply hu q
  exact Fintype.mem_piFinset.mpr fun i =>
    (congrArg (fun f => q i ∈ f.support) (congrFun he i)).mp (Fintype.mem_piFinset.mp hq i)

theorem tensor_recombine (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (ht : MeetsHeight t) (z : (∀ i, (D.places.tests i).Index) → ℂ) :
    tensorRows (Y := fun _ => ζ.RegularStableClass V) (localSum h r) z t =
      tensorRows (Y := fun _ => ζ.RegularStableClass V) (localSum h r) z
        (fun _ => recombine t hV ht) := by
  have he (i : V) : localSum h r i (t i) = localSum h r i (recombine t hV ht) :=
    localSum_eq h r i (recombine_factors hV t ht i).symm
  simp only [tensorRows,LinearMap.pi_apply,he]

variable (l : GlobalLeviEmbedding M G) (s : Finset V)
    (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V) (c : l.Center Z W)
    {B : DistributionBasis ζ V (hecke ζ V hV ((centralHeight W).2.2.2 V) K)}
    (N : B.RegularNormalization) (a : ζ.RegularStableClass V → ℂˣ)
    (hr : ∀ δ (p : FactorChoice.Allowed δ),
      (localChoices h δ).ratio N p = a δ * ∏ i, localRatios h r δ i (p.val i))

include hr in
theorem recombined_read (ht : MeetsHeight t) (f : D.places.functions l s) :
    D.rowValues (I := fun _ => ζ.RegularStableClass V) (localSum h r) l s f t =
      scaledRead N a (D.stableSpan l s hV hp c B f) (recombine t hV ht) := by
  have he := D.rowValues_eq (I := fun _ => ζ.RegularStableClass V) (localSum h r) l s f
  exact (congrFun he t).trans ((tensor_recombine h r t hV ht (D.places.regular l s f)).trans
    ((congrFun he (fun _ => recombine t hV ht)).symm.trans
      (stableSpan_read l s hp hV c N (localChoices h) (localRatios h r)
        (fun δ p => admissible_single hV δ p) a hr f (recombine t hV ht))))

end Langlands.Stabilization.Geometric.LeviMeasuredPlaces
