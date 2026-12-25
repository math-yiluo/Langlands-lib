import Langlands.Stabilization.Geometric.UnipotentFactorization
import Langlands.Stabilization.Geometric.UnipotentBoundedProof
import Langlands.Stabilization.Geometric.Descent.UnipotentOrbit
import Langlands.Stabilization.Geometric.Descent.OrbitalSemisimple
import Langlands.Stabilization.Geometric.Descent.UnipotentBlocks

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj

universe u v w r t

namespace Langlands.Stabilization.Geometric

open GlobalCentralTorus Descent

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
  {Z : GlobalCentralTorus G} {ζ : Z.Character} {S V : Finset (Place F)}

/-- Changing the representative of an orbital class does not change its orbit. -/
theorem GlobalCentralTorus.Character.OrbitalClass.eq_orbit_of_mem (c : ζ.OrbitalClass S)
    {j : G.Indices S} {x : G.ComponentPoints S j} (hx : (⟨j, x⟩ : G.Points S) ∈ c.val) :
    c.val = Z.orbit (Z.domain S) j x := by
  obtain ⟨_, k, y, _, hy, _⟩ := c.property
  rw [hy] at hx ⊢
  obtain ⟨z, h, he⟩ := hx
  obtain rfl : k = j := (congrArg Sigma.fst he).symm
  rw [eq_of_heq (Sigma.mk.inj he).2]
  ext p
  constructor
  · rintro ⟨t, g, rfl⟩
    refine ⟨t * z⁻¹, g * h⁻¹, ?_⟩
    rw [map_mul, map_inv, map_mul (MulAut.conj _), Z.conj_embedAt, mul_assoc,
      inv_mul_cancel_left, ← MulAut.mul_apply, ← map_mul, Subgroup.coe_mul,
      Subgroup.coe_inv, inv_mul_cancel_right]
  · rintro ⟨t, g, rfl⟩
    refine ⟨t * z, g * h, ?_⟩
    rw [map_mul (MulAut.conj _), Z.conj_embedAt, map_mul, mul_assoc, Subgroup.coe_mul,
      map_mul, MulAut.mul_apply]

private theorem unipotentFactor_mem {T : GeometricTests ζ S} (D : DistributionBasis ζ S T)
    (a : RationalOrbit ζ S) (ha : D.orbital a.orbitalClass ∈ D.Γunip) :
    (⟨G.indices S a.i, G.rationalAt S a.i (a.s⁻¹ * a.x)⟩ : G.Points S) ∈ a.orbitalClass.val := by
  change Z.IsIdentityClass (Z.domain S) (D.semisimple _).val at ha
  rw [a.semisimple_orbital D] at ha
  obtain ⟨z, hz⟩ := (isIdentityClass_iff_mem_range a.mem_semisimpleClass).mp ha
  change Z.embedAt S (G.indices S a.i) z = G.rationalAt S a.i a.s at hz
  refine ⟨z⁻¹, 1, ?_⟩
  simp only [map_mul, map_inv, hz, Subgroup.coe_one, map_one, MulAut.one_apply]

private theorem bounded_at_added [DecidableEq (Place F)] (Z : GlobalCentralTorus G)
    {i : G.Index} {x : (G.component i).points} (hx : G.BoundedOutside V i x) :
    Z.IsBoundedModulo (S \ V) (G.rationalAt (S \ V) i x) := by
  let W := S \ V
  let j := G.indices W i
  let C (w : W) := (G.localGroup w.val).component (j w)
  let (w : W) : TopologicalSpace (C w).points := (C w).pointTopology
  have h (w : W) : ∃ K : Subgroup (C w).points, IsCompact (K : Set (C w).points) ∧
      G.rationalAt W i x w ∈ K := hx w.val (Finset.mem_sdiff.mp w.property).2
  choose K hK hmem using h
  refine ⟨Set.univ.pi (fun w : W => (K w : Set (C w).points)), isCompact_univ_pi hK, ?_⟩
  intro n
  refine ⟨1, ?_⟩
  rw [map_one, mul_one]
  exact fun w _ => (K w).zpow_mem (hmem w) n

private theorem original_orbit (h : V ⊆ S) (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    {T : GeometricTests ζ V} (D : DistributionBasis ζ V T) (a : RationalOrbit ζ S) :
    ∃ c : ζ.OrbitalClass V, D.orbital c ∈ D.Γunip ∧
      (⟨G.indices V a.i, G.rationalAt V a.i (a.s⁻¹ * a.x)⟩ : G.Points V) ∈ c.val := by
  have hu : (G.component a.i).Unipotent (a.s⁻¹ * a.x) := by
    obtain ⟨u, hu, _, he⟩ := a.jordan.2
    rwa [he, inv_mul_cancel_left]
  have hl (v : V) : ((G.localGroup v.val).component (G.indices V a.i v)).Unipotent
      (G.rationalAt V a.i (a.s⁻¹ * a.x) v) := by
    let w : S := ⟨v.val, h v.property⟩
    change ((G.localGroup w.val).component (G.indices S a.i w)).Unipotent
      (G.rationalAt S a.i (a.s⁻¹ * a.x) w)
    obtain ⟨u, hloc, _, he⟩ := (a.atPlaces w).2
    rwa [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, he, inv_mul_cancel_left]
  let b := RationalOrbit.ofUnipotent ζ hV a.i _ hu hl ((unipotentBounded (F := F)).2 a V hV)
  exact ⟨b.orbitalClass, b.mem_Γunip_of_one D rfl, b.mem_orbitalClass⟩

variable [DecidableEq (Place F)] {A : CoefficientCase.{u,v,w,r} F}

theorem CoefficientCase.Enlargement.productClass_injective (Y : A.Enlargement S) :
    Function.Injective (fun x : A.ζ.OrbitalClass A.V × A.Z.unramifiedClasses A.V S =>
      Y.P.productClass x.1 x.2) := by
  have he (c : A.ζ.OrbitalClass A.V) (k : A.Z.unramifiedClasses A.V S) :
      Y.I.product (A.D.orbital c) k = Y.D.orbital (Y.P.productClass c k) :=
    Finsupp.single_left_injective (one_ne_zero : (1 : ℂ) ≠ 0)
      ((Y.I.pair_eq _ _).symm.trans (Y.P.pair_orbital c k))
  rintro ⟨c, k⟩ ⟨d, l⟩ (h : Y.P.productClass c k = Y.P.productClass d l)
  have hp : (A.D.orbital c, k) = (A.D.orbital d, l) :=
    Y.I.product_injective ((he c k).trans ((congrArg Y.D.orbital h).trans (he d l).symm))
  exact Prod.ext (A.D.orbital.injective (congrArg Prod.fst hp)) (Prod.mk.inj hp).2

theorem unipotentFactorization : UnipotentFactorizationStatement.{u,v,w,r,t} := by
  intro F _ _ _ A S Y
  suffices hm : ∀ a : RationalOrbit A.ζ S, Y.D.orbital a.orbitalClass ∈ Y.D.Γunip →
      let z : A.G.Points S := ⟨A.G.indices S a.i, A.G.rationalAt S a.i (a.s⁻¹ * a.x)⟩
      ∃ (c : A.ζ.OrbitalClass A.V) (k : A.Z.unramifiedClasses A.V S),
        a.orbitalClass = Y.P.productClass c k ∧ A.D.orbital c ∈ A.D.Γunip ∧
        A.G.restrictPoints Y.P.subset z ∈ c.val ∧ A.G.restrictPoints Finset.sdiff_subset z ∈ k.val ∧
        ∀ c' k', a.orbitalClass = Y.P.productClass c' k' → c' = c ∧ k' = k by
    refine ⟨hm, ?_⟩
    intro B P
    choose c k he using fun b => hm (P.rep b) (P.unip b)
    refine ⟨⟨P, c, k, fun b => (he b).1⟩, rfl, ?_⟩
    rintro ⟨P', d, l, h⟩ (rfl : P' = P)
    have hd (b : B) := (he b).2.2.2.2 (d b) (l b) (h b)
    obtain rfl : d = c := funext fun b => (hd b).1
    obtain rfl : l = k := funext fun b => (hd b).2
    rfl
  intro a ha z
  obtain ⟨c, hc, hc'⟩ := original_orbit Y.P.subset A.T.arch A.D a
  let W := S \ A.V
  let j := A.G.indices W a.i
  let x := A.G.rationalAt W a.i (a.s⁻¹ * a.x)
  have hx : A.Z.IsBoundedModulo W x :=
    bounded_at_added A.Z ((unipotentBounded (F := F)).2 a A.V A.T.arch)
  let k : A.Z.unramifiedClasses A.V S :=
    ⟨A.Z.orbit (fun _ => ⊤) j x, ⟨j, ⟨x, Subgroup.mem_top _⟩, rfl⟩,
      ⟨j, x⟩, A.Z.mem_orbit _ j x, hx⟩
  have hk : A.G.restrictPoints Finset.sdiff_subset z ∈ k.val :=
    A.Z.mem_orbit (fun _ => ⊤) j x
  have he : a.orbitalClass = Y.P.productClass c k := by
    apply Subtype.ext
    exact (a.orbitalClass.eq_orbit_of_mem (unipotentFactor_mem Y.D a ha)).trans
      ((Y.P.productClass c k).eq_orbit_of_mem (Y.P.productClass_mem c k z hc' hk)).symm
  refine ⟨c, k, he, hc, hc', hk, fun c' k' he' => ?_⟩
  have h : (c', k') = (c, k) := Y.productClass_injective (he'.symm.trans he)
  exact Prod.mk.inj h

end Langlands.Stabilization.Geometric
