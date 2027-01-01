import Langlands.Endoscopy.Classification.LocalPrincipalRationalChamber
import Langlands.Endoscopy.SimultaneousTransfer.LeviChamberProof
import Langlands.Endoscopy.SimultaneousTransfer.MatrixChamberProof
import Langlands.Topology.LocallyProfiniteProof

/-! # Pulling geometric chambers back to rational points -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme Langlands.GeneralLinear SimultaneousTransfer
open scoped PointInstances
universe u g m v r

namespace RadicalMatrices

private theorem stable_subgroup {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    (f : H ≃ₜ* H) (d : ℕ) (hd : 0 < d)
    (hc : ∀ x, Tendsto (fun k : ℕ => f^[d * k] x) atTop (𝓝 1)) :
    ∃ V : OpenSubgroup H, IsCompact (V : Set H) ∧ (∀ x ∈ V, f x ∈ V) ∧
      ∀ x, ∃ k : ℕ, f^[k] x ∈ V := by
  obtain ⟨K,hK,_⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig H).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib).2 Set.univ univ_mem
  let V : Subgroup H :=
    { carrier := {x | ∀ n : ℕ, f^[n] x ∈ K}
      one_mem' := by
        intro n
        rw [Function.iterate_fixed (map_one f)]
        exact K.one_mem
      mul_mem' := by
        intro x y hx hy n
        have he : f^[n] (x * y) = f^[n] x * f^[n] y := by
          induction n with
          | zero => rfl
          | succ n ih => simp only [Function.iterate_succ_apply', ih, map_mul]
        rw [he]
        exact K.mul_mem (hx n) (hy n)
      inv_mem' := by
        intro x hx n
        have he : f^[n] x⁻¹ = (f^[n] x)⁻¹ := by
          induction n with
          | zero => rfl
          | succ n ih => simp only [Function.iterate_succ_apply', ih, map_inv]
        rw [he]
        exact K.inv_mem (hx n) }
  have hclosed : IsClosed (V : Set H) := by
    have he : (V : Set H) = ⋂ n : ℕ, f^[n] ⁻¹' (K : Set H) := by
      ext x
      rw [Set.mem_iInter]
      rfl
    rw [he]
    exact isClosed_iInter fun n => K.isClosed.preimage (f.continuous.iterate n)
  have hentry (x : H) : ∃ k : ℕ, f^[k] x ∈ V := by
    have ht : ∀ᶠ k : ℕ in atTop, ∀ j : Fin d, f^[d * k] (f^[j.val] x) ∈ K :=
      eventually_all.mpr fun j =>
        (hc (f^[j.val] x)).eventually (K.isOpen.mem_nhds K.one_mem)
    obtain ⟨k,hk⟩ := eventually_atTop.1 ht
    refine ⟨d * k, fun n => ?_⟩
    have h := hk (n / d + k) (Nat.le_add_left ..) ⟨n % d, Nat.mod_lt n hd⟩
    change f^[d * (n / d + k)] (f^[n % d] x) ∈ K at h
    rw [← Function.iterate_add_apply] at h ⊢
    rwa [Nat.mul_add, add_comm _ (n % d), ← add_assoc, Nat.mod_add_div] at h
  have cover : ⋃ n : ℕ, f^[n] ⁻¹' (V : Set H) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (hentry x)
  obtain ⟨n,x,hx⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n => hclosed.preimage (f.continuous.iterate n)) cover
  have ho : IsOpenMap f^[n] := by
    clear hx
    induction n with
    | zero => exact (Homeomorph.refl H).isOpenMap
    | succ n ih => exact ih.comp f.toHomeomorph.isOpenMap
  have hv := V.isOpen_of_mem_nhds (mem_of_superset
    (ho.image_mem_nhds (mem_interior_iff_mem_nhds.mp hx)) (Set.image_preimage_subset ..))
  refine ⟨⟨V,hv⟩, hK.of_isClosed_subset hclosed (fun _ h => h 0), ?_, hentry⟩
  exact fun x hx n => hx (n + 1)

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] {α : G ≅ G} {β : M ≅ M}
    {U : LocalGroup.{g}} {I : LocalGroup.{m}} {θ : MulAut U.X} {τ : MulAut I.X}
    {D : Descent U θ I τ} {L : LeviCoordinates α β}
    {e : OrbitModel U θ α} {i : OrbitModel I τ β}
    {n : ℕ} {B : BlockShape n} {K : Type v} [NormedField K] {J : Type r}
    {A : L.WeightMatrices B K J}

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [CharZero F]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom] in
private theorem contracts (h : RadicalMatrices D i A) (x : I.X)
    (hc : ∀ j, ∀ y ∈ B.unipotentSubgroup K,
      let a := A.value j (L.geometricInclusion (i.extend x))
      Tendsto (fun k : ℕ => a ^ k * y * (a ^ k)⁻¹) atTop (𝓝 1)) :
    D.Contracts x := by
  let : LocallyCompactSpace D.chart.U := D.chart.closed.locallyCompactSpace
  obtain ⟨_,_,d,ρ,hd,he,hu,ha⟩ := h
  apply stable_subgroup (D.chart.adU x) d hd
  intro y
  rw [he.tendsto_nhds_iff, map_one]
  refine tendsto_pi_nhds.mpr fun j => ?_
  let a := A.value j (L.geometricInclusion (i.extend x))
  have hpow (k : ℕ) :
      ρ ((D.chart.adU x)^[d * k] y) j = a ^ k * ρ y j * (a ^ k)⁻¹ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ha, ih, pow_succ', mul_inv_rev]
      simp only [a, mul_assoc]
  exact (hc j _ (hu y j)).congr (fun k => (hpow k).symm)

private theorem conjugate (h : LeviModel L D e i)
    {C : Set (rationalPoints (geometricGroup M))} (hc : L.GeometricChamber C)
    (x : I.X) (hx : x ∈ i.chamber C) (y : I.X) (hy : y ∈ i.chamber C)
    (hxy : (TwistedSpace.ofAut θ).IsConjugate ⊤ (D.chart.i x) (D.chart.i y)) :
    (TwistedSpace.ofAut τ).IsConjugate ⊤ x y := by
  obtain ⟨s,_,hs⟩ := hxy
  have heq := congrArg e.e hs
  rw [e.action, ← D.inclusion, ← D.inclusion y, h.point, h.point] at heq
  obtain ⟨t,_,ht⟩ := (leviChamber L C hc).2 (i.e x) hx (i.e y) hy (e.e s) heq
  refine ⟨i.e.symm t, Subgroup.mem_top _, i.e.injective ?_⟩
  rw [i.action, i.e.apply_symm_apply, ht]

end RadicalMatrices

set_option maxHeartbeats 650000 in
/-- Obtain the rational chambers and enlarge compact translates to their power chambers. -/
theorem rationalChamber : RationalChamberStatement.{u,g,m,v,r} := by
  intro F _ _ _ _ _ G M _ _ _ _ α β U I θ τ D L e i n B K _ J A π w b
    hmodel hmat hdesc hπ hb hw hbound hlast hfirst
  have chamber (p : Kˣ) (hp : ‖(p : K)‖ < 1) (hg : A.descends p) :
      L.GeometricChamber (A.chamber p w) ∧ D.Chamber (i.chamber (A.chamber p w)) := by
    have h := LeviCoordinates.matrixChamber A p w b hp hb hw hbound hlast hfirst
    have hgeom := h.1 hg
    exact ⟨hgeom, fun x hx => hmat.contracts x (h.2.1 (i.extend x) hx),
      RadicalMatrices.conjugate hmodel hgeom⟩
  refine ⟨chamber π hπ hdesc, ?_⟩
  intro hfin V φ S z hS hz hray
  have hpow (k : ℕ) : A.descends (π ^ k) := by
    intro σ j
    obtain ⟨l,f,g,hf,hfix,hg,hconj⟩ := hdesc σ j
    exact ⟨l,f,g,hf,by rw [map_pow, hfix],hg,hconj⟩
  let a := fun k (x : rationalPoints (geometricGroup M)) => i.extend (z k) * x
  have ha (k : ℕ) (x : I.X) : a k (i.extend x) = i.extend (z k * x) := by
    simp only [a, OrbitModel.extend, baseChangeBasePoint, map_mul, constantPoint_mul]
  have hentry := (LeviCoordinates.matrixChamber A π w b hπ hb hw hbound hlast hfirst).2.2.2.2
    hfin (i.extend '' S) a
    (by
      intro j
      rw [Set.image_image]
      exact hS.image (hmat.1 j))
    (by
      rintro j _ ⟨x,_,rfl⟩
      exact hmat.2.1 j x)
    (by
      rintro k j _ ⟨x,hx,rfl⟩
      rw [ha]
      exact hz k j x hx)
  filter_upwards [hentry, hray, eventually_gt_atTop 0] with k hmem hcompact hk
  have hp : ‖((π ^ k : Kˣ) : K)‖ < 1 := by
    rw [Units.val_pow_eq_pow_val, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hπ hk.ne'
  obtain ⟨hg, hc⟩ := chamber _ hp (hpow k)
  refine ⟨hg,hc,fun x hx => ⟨(hcompact.2 x hx).1, fun m hm => ?_⟩⟩
  obtain ⟨ht,heq⟩ := (hcompact.2 x hx).2 m hm
  refine ⟨?_,heq⟩
  obtain ⟨y,hy,hym⟩ := ht
  rw [← hym]
  change i.extend (z k * y) ∈ A.chamber (π ^ k) w
  rw [← ha]
  exact hmem _ ⟨y,hy,rfl⟩

end Langlands.Endoscopy.Classification.PrincipalCuts
