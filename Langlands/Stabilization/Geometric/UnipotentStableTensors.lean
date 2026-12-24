import Langlands.Stabilization.Geometric.UnipotentTensorCoordinates
import Langlands.Stabilization.Geometric.UnipotentOrbitalFiniteness
import Langlands.Stabilization.Geometric.Descent.UnipotentOrbit
import Langlands.Stabilization.Geometric.TransferRows

/-! # Stable orbital sums on tensor tests -/

noncomputable section

open Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula MeasureTheory
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {V S : Finset (Place F)}
    {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}

namespace GlobalKGroup

private def assemble (G : GlobalKGroup F) (V : Finset (Place F))
    (p : ∀ v : V, Σ i, ((G.localGroup v.val).component i).points) : G.Points V :=
  ⟨fun v => (p v).1, fun v => (p v).2⟩

theorem exists_restrictPoints [DecidableEq (Place F)] (h : V ⊆ S)
    (x : G.Points V) (y : G.Points (S \ V)) :
    ∃ z : G.Points S, G.restrictPoints h z = x ∧
      G.restrictPoints Finset.sdiff_subset z = y := by
  let p (w : S) : Σ i, ((G.localGroup w.val).component i).points :=
    if hw : w.val ∈ V then ⟨x.1 ⟨w.val,hw⟩, x.2 ⟨w.val,hw⟩⟩ else
      ⟨y.1 ⟨w.val,Finset.mem_sdiff.mpr ⟨w.property,hw⟩⟩,
        y.2 ⟨w.val,Finset.mem_sdiff.mpr ⟨w.property,hw⟩⟩⟩
  refine ⟨assemble G S p, ?_, ?_⟩
  · apply congrArg (assemble G V) (a₁ := fun v => p ⟨v.val,h v.property⟩)
      (a₂ := fun v => ⟨x.1 v,x.2 v⟩)
    funext v
    exact dite_eq_left v.property
  · apply congrArg (assemble G (S \ V))
      (a₁ := fun v => p ⟨v.val,Finset.sdiff_subset v.property⟩)
      (a₂ := fun v => ⟨y.1 v,y.2 v⟩)
    funext v
    exact dite_eq_right (Finset.mem_sdiff.mp v.property).2

end GlobalKGroup

theorem GlobalCentralTorus.StableRelated.restrict {x y : G.Points S} (h : Z.StableRelated x y)
    (i : V ⊆ S) : Z.StableRelated (G.restrictPoints i x) (G.restrictPoints i y) :=
  fun v => h ⟨v.val,i v.property⟩

theorem GlobalCentralTorus.RegularModTorus.restrict {x : G.Points S} (h : Z.RegularModTorus x)
    (i : V ⊆ S) : Z.RegularModTorus (G.restrictPoints i x) :=
  fun v => h ⟨v.val,i v.property⟩

attribute [local instance] GeometricTests.partTopology

theorem DistributionBasis.OrbitalRatio.vanishes {T : GeometricTests ζ S}
    {D : DistributionBasis ζ S T} {c : ζ.OrbitalClass S} {j : G.Indices S}
    {x : Z.domain S j} {m : OrbitalLift.QuotientMeasure x} {a : ℂˣ}
    (h : D.OrbitalRatio c m a) (f : T.space)
    (hf : ∀ p : Z.Domain S, GeometricTests.forgetHeight Z S p ∈ c.val → f.val p = 0) :
    D.invariant (D.orbital c) f = 0 := by
  refine (mul_eq_zero.mp ((h.value_eq f).symm.trans ?_)).resolve_left (Units.ne_zero a)
  have he : twistedOrbitFunction (MonoidHom.id _) x (fun y => f.val ⟨j,y⟩) = 0 := by
    funext q
    induction q using Quotient.inductionOn with
    | h b =>
      apply hf ⟨j,b⁻¹ * x * b⟩
      rw [← h.represents]
      refine ⟨1,b⁻¹,?_⟩
      simp [GeometricTests.forgetHeight]
  simp [OrbitalLift.value, orbitalIntegral, twistedOrbitalIntegral, he]

namespace CoefficientCase

variable {A : CoefficientCase.{u,v,w,r} F}

theorem nonempty_extended (A : CoefficientCase.{u,v,w,r} F) (hr : TransferRowsStatement.{u}) :
    Nonempty A.D.ΔE := by
  let i := A.G.nonempty.some
  let x := Descent.RationalOrbit.ofUnipotent A.ζ A.T.arch i 1
    (by intro n ρ; simp) (by intro v n ρ; simp [GlobalKGroup.rationalAt])
    (A.G.boundedOutside_one i A.T.arch)
  let a := A.D.orbital x.orbitalClass
  have h := (hr A.D).2.2.2.2.1 a a
  rw [Finsupp.single_eq_same] at h
  obtain ⟨d,_,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
  exact ⟨d⟩

namespace Enlargement

variable [DecidableEq (Place F)] (Y : A.Enlargement S)

/-- Ordinary product classes for regular orbital integration. The extra
classes may be unbounded. At unbounded classes require the ordinary
orbital integral factorization on each regular stable class. -/
structure RegularProducts where
  K : Set (Set (A.G.Points (S \ A.V)))
  classes : K ⊆ A.Z.Classes (V := S \ A.V) (fun _ => ⊤)
  pair : (A.ζ.OrbitalClass A.V × ↥K) ↪ A.ζ.OrbitalClass S
  mem : ∀ c k z, A.G.restrictPoints Y.P.subset z ∈ c.val →
    A.G.restrictPoints Finset.sdiff_subset z ∈ k.val → z ∈ (pair (c,k)).val
  covers : ∀ (δ : A.ζ.RegularStableClass S) d, d ∈ δ.orbits →
    ∀ z ∈ d.val, (A.G.restrictPoints Y.P.subset z).2 ∈
      A.Z.domain A.V (A.G.restrictPoints Y.P.subset z).1 →
    ∃ (c : A.ζ.OrbitalClass A.V) (k : ↥K), A.G.restrictPoints Y.P.subset z ∈ c.val ∧
      A.G.restrictPoints Finset.sdiff_subset z ∈ k.val
  unbounded : ∀ (δ : A.ζ.RegularStableClass S) (k : ↥K),
    k.val ∉ A.Z.unramifiedClasses A.V S → ∀ g, ∃ t : ℂ, ∀ c, pair (c,k) ∈ δ.orbits →
    ∀ f, Y.D.invariant (Y.D.orbital (pair (c,k))) (Y.P.tensor f g) =
      A.D.invariant (A.D.orbital c) f * t

namespace RegularProducts

variable {Y} (P : Y.RegularProducts) (δ : A.ζ.RegularStableClass S) (k : ↥P.K)

theorem exists_point (k : ↥P.K) : k.val.Nonempty := by
  obtain ⟨j,x,h⟩ := P.classes k.property
  rw [h]
  exact ⟨_, A.Z.mem_orbit _ j x.val⟩

theorem lift {c : A.ζ.OrbitalClass A.V} {x : A.G.Points A.V} (hx : x ∈ c.val)
    {y : A.G.Points (S \ A.V)} (hy : y ∈ k.val) :
    ∃ z ∈ (P.pair (c,k)).val, A.G.restrictPoints Y.P.subset z = x ∧
      A.G.restrictPoints Finset.sdiff_subset z = y := by
  obtain ⟨z,hz,hw⟩ := GlobalKGroup.exists_restrictPoints Y.P.subset x y
  exact ⟨z,P.mem c k z (hz.symm ▸ hx) (hw.symm ▸ hy),hz,hw⟩

def fibre : Finset (A.ζ.OrbitalClass A.V) :=
  δ.orbits.preimage (fun c => P.pair (c,k))
    (Function.Injective.injOn fun _ _ h => congrArg Prod.fst (P.pair.injective h))

theorem mem_fibre (c : A.ζ.OrbitalClass A.V) :
    c ∈ P.fibre δ k ↔ P.pair (c,k) ∈ δ.orbits := Finset.mem_preimage

/-- Hold the extra orbit fixed in a regular stable class. -/
def original (h : (P.fibre δ k).Nonempty) : A.ζ.RegularStableClass A.V where
  orbits := P.fibre δ k
  nonempty := h
  regular := by
    intro c hc x hx
    obtain ⟨y,hy⟩ := P.exists_point k
    obtain ⟨z,hz,rfl,_⟩ := P.lift k hx hy
    exact (δ.regular _ ((P.mem_fibre δ k c).mp hc) z hz).restrict Y.P.subset
  related := by
    intro c hc x hx d hd u hu
    obtain ⟨y,hy⟩ := P.exists_point k
    obtain ⟨z,hz,rfl,_⟩ := P.lift k hx hy
    obtain ⟨w,hw,rfl,_⟩ := P.lift k hu hy
    exact (δ.related _ ((P.mem_fibre δ k c).mp hc) z hz _
      ((P.mem_fibre δ k d).mp hd) w hw).restrict Y.P.subset
  complete := by
    intro c hc x hx d u hu hxu
    obtain ⟨y,hy⟩ := P.exists_point k
    obtain ⟨z,hz,rfl,ez⟩ := P.lift k hx hy
    obtain ⟨w,hw,rfl,ew⟩ := P.lift k hu hy
    have hm := (P.mem_fibre δ k c).mp hc
    apply (P.mem_fibre δ k d).mpr
    apply δ.complete _ hm z hz _ w hw
    have h' : A.Z.StableRelated (A.G.restrictPoints (V := S \ A.V) Finset.sdiff_subset z)
        (A.G.restrictPoints Finset.sdiff_subset w) := by
      rw [ew.trans ez.symm]
      exact (δ.related _ hm z hz _ hm z hz).restrict _
    intro v
    by_cases hv : v.val ∈ A.V
    · exact hxu ⟨v.val,hv⟩
    · exact h' ⟨v.val,Finset.mem_sdiff.mpr ⟨v.property,hv⟩⟩

theorem pair_bounded (hk : k.val ∈ A.Z.unramifiedClasses A.V S) (c : A.ζ.OrbitalClass A.V) :
    P.pair (c,k) = Y.P.productClass c ⟨k.val,hk⟩ := by
  obtain ⟨y,hy⟩ := P.exists_point k
  obtain ⟨x,hx⟩ : c.val.Nonempty := by
    obtain ⟨_,j,t,_,he,_⟩ := c.property
    rw [he]
    exact ⟨_, A.Z.mem_orbit _ j t.val⟩
  obtain ⟨z,hz,rfl,rfl⟩ := P.lift k hx hy
  have hz' := Y.P.productClass_mem c ⟨k.val,hk⟩ z hx hy
  exact Subtype.ext ((A.Z.orbit_eq_of_point hz).symm.trans (A.Z.orbit_eq_of_point hz'))

theorem factor (g : Y.P.tests) :
    ∃ t : ℂ, ∀ c ∈ P.fibre δ k, ∀ f,
      Y.D.invariant (Y.D.orbital (P.pair (c,k))) (Y.P.tensor f g) =
        A.D.invariant (A.D.orbital c) f * t := by
  by_cases hk : k.val ∈ A.Z.unramifiedClasses A.V S
  · refine ⟨Y.P.orbital ⟨k.val,hk⟩ g, fun c _ f => ?_⟩
    have e := Y.P.pair_apply (A.D.orbital c) ⟨k.val,hk⟩ f g
    rw [Y.P.pair_orbital, Finsupp.sum_single_index (by simp), one_mul] at e
    rw [P.pair_bounded k hk]
    exact e
  · obtain ⟨t,ht⟩ := P.unbounded δ k hk g
    exact ⟨t,fun c hc => ht c ((P.mem_fibre δ k c).mp hc)⟩

theorem off_range (N : Y.D.RegularNormalization) (f : A.T.space) (g : Y.P.tests)
    (d : A.ζ.OrbitalClass S) (hd : d ∈ δ.orbits) (hn : d ∉ Set.range P.pair) :
    Y.D.invariant (Y.D.orbital d) (Y.P.tensor f g) = 0 := by
  obtain ⟨_,ha⟩ := N.orbitalRatio δ
  apply (ha ⟨d,hd⟩).vanishes
  intro p hp
  rw [Y.P.tensor_apply]
  split
  · rename_i h
    obtain ⟨c,k,hc,hk⟩ := P.covers δ d hd _ hp h
    have h' := P.mem c k _ hc hk
    exact (hn ⟨(c,k),Subtype.ext ((A.Z.orbit_eq_of_point h').symm.trans
      (A.Z.orbit_eq_of_point hp))⟩).elim
  · exact zero_mul _

theorem sum_fibre (N : A.D.RegularNormalization) (f : A.T.space) (hf : f ∈ A.D.stablyNull)
    (g : Y.P.tests) :
    (∑ c ∈ P.fibre δ k, Y.D.invariant (Y.D.orbital (P.pair (c,k))) (Y.P.tensor f g)) = 0 := by
  obtain ⟨t,ht⟩ := P.factor δ k g
  rcases (P.fibre δ k).eq_empty_or_nonempty with he | he
  · rw [he, Finset.sum_empty]
  rw [N.kernel, A.D.mem_regularStableKernel] at hf
  have hz := hf (P.original δ k he)
  rw [DistributionBasis.regularStableSum, LinearMap.sum_apply] at hz
  calc
    _ = (∑ c ∈ P.fibre δ k, A.D.invariant (A.D.orbital c) f) * t := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun c hc => ht c hc f)
    _ = 0 := congrArg (· * t) hz |>.trans (zero_mul _)

include P in
theorem stablyNull (N : A.D.RegularNormalization) (N' : Y.D.RegularNormalization)
    (f : A.T.space) (hf : f ∈ A.D.stablyNull) (g : Y.P.tests) :
    Y.P.tensor f g ∈ Y.D.stablyNull := by
  rw [N'.kernel, Y.D.mem_regularStableKernel]
  intro δ
  let b (d : A.ζ.OrbitalClass S) := Y.D.invariant (Y.D.orbital d) (Y.P.tensor f g)
  let s := δ.orbits.preimage P.pair P.pair.injective.injOn
  rw [DistributionBasis.regularStableSum, LinearMap.sum_apply,
    ← Finset.sum_preimage P.pair δ.orbits P.pair.injective.injOn b (P.off_range δ N' f g)]
  have hm : ∀ i ∈ s, i.2 ∈ s.image Prod.snd := fun _ h => Finset.mem_image_of_mem _ h
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_eq_zero fun k _ => ?_
  refine Eq.trans ?_ (P.sum_fibre δ k N f hf g)
  refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
  · rintro ⟨c,k'⟩ hi
    obtain ⟨hc,rfl⟩ := Finset.mem_filter.mp hi
    exact (P.mem_fibre _ _ _).mpr (Finset.mem_preimage.mp hc)
  · intro i hi j hj h
    exact Prod.ext h ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  · intro c hc
    exact ⟨(c,k), Finset.mem_filter.mpr
      ⟨Finset.mem_preimage.mpr ((P.mem_fibre _ _ _).mp hc),rfl⟩,rfl⟩
  · intro i hi
    have he : i = (i.1,k) := Prod.ext rfl (Finset.mem_filter.mp hi).2
    exact congrArg (fun j => b (P.pair j)) he

include P in
theorem stableTensor (N : A.D.RegularNormalization) (N' : Y.D.RegularNormalization)
    (hp : Y.OrdinaryProducts) (hi : LinearIndependent ℂ Y.P.orbital)
    (hr : TransferRowsStatement.{u}) : Y.StableTensor := by
  obtain ⟨d⟩ := A.nonempty_extended hr
  exact ⟨P.stablyNull N N',hp.stable_ne_zero hi d⟩

end RegularProducts
end Enlargement
end CoefficientCase
end Langlands.Stabilization.Geometric
