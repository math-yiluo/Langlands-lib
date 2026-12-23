import Langlands.Endoscopy.SimultaneousTransfer.NormDensity
import Langlands.Endoscopy.SimultaneousTransfer.NormOpen
import Langlands.Endoscopy.SimultaneousTransfer.NormCocharacter
import Langlands.Endoscopy.SimultaneousTransfer.NormFixed
import Langlands.GroupScheme.Absolute.BorelPointContainmentDensity

noncomputable section
universe u
open CategoryTheory CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open Filter Topology TopologicalSpace
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.AlgebraicGeometry.ClosedRationalPoints

set_option backward.isDefEq.respectTransparency false

namespace NormChart
variable {K : Type u} [Field K]
  {G H : GroupScheme (Spec (CommRingCat.of K))} {α : G ≅ G} {θ : H ≅ H}

/-- An inner power over the given field gives an inner power over its algebraic closure. -/
private theorem geometric_order (n : ℕ) (hn : 0 < n) (p : rationalPoints G)
    (hp : (fun a : G ≅ G => a ≪≫ α)^[n] (Iso.refl G) = G.innerIso p) :
    FiniteGeometricOuterOrder α := by
  let b := GroupScheme.baseChange (toAlgebraicClosure K)
  have h (m : ℕ) : b.map ((fun a : G ≅ G => a ≪≫ α)^[m] (Iso.refl G)).hom =
      ((fun a : b.obj G ≅ b.obj G => a ≪≫ b.mapIso α)^[m] (Iso.refl _)).hom := by
    induction m with
    | zero => exact b.map_id _
    | succ m ih =>
      rw [Function.iterate_succ_apply', Iso.trans_hom, Functor.map_comp, ih,
        Function.iterate_succ_apply', Iso.trans_hom, Functor.mapIso_hom]
  refine ⟨n, hn, baseChangeBasePoint (toAlgebraicClosure K) G p, Iso.ext ?_⟩
  rw [← h, hp, baseChange_innerIso_hom]

variable [IsAlgClosed K] [CharZero K]
local notation "𝕋" => CommGroupScheme.toGrp (Gm (Spec (CommRingCat.of K)))

/-- A nonempty open of the multiplicative group meets any cofinite set of parameters. -/
private theorem choose_scalar {V : Set (𝕋).X.left} (ho : IsOpen V) (hn : V.Nonempty)
    {P : rationalPoints 𝕋 → Prop} (hp : ∀ᶠ z in cofinite, P z) :
    ∃ z : rationalPoints 𝕋, z.left (IsLocalRing.closedPoint K) ∈ V ∧ P z := by
  have : Smooth (𝕋).X.hom := isSplitTorus_gm.smooth
  have : IsIntegral (𝕋).X.left := isSplitTorus_gm.isIntegral
  let e : rationalPoints 𝕋 ≃* Kˣ := Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of K)))
  let u (n : ℕ) := Units.mk0 ((n + 1 : ℕ) : K) (Nat.cast_ne_zero.mpr n.succ_ne_zero)
  have : Infinite Kˣ := Infinite.of_injective u fun m n h =>
    Nat.succ.inj (Nat.cast_injective (R := K) (congrArg Units.val h))
  have : Infinite (rationalPoints 𝕋) := Infinite.of_injective e.symm e.symm.injective
  let S := {z : rationalPoints 𝕋 | ¬ P z}
  have hs : S.Finite := eventually_cofinite.mp hp
  let W : Set (𝕋).X.left := ⋃ z ∈ S, {z.left (IsLocalRing.closedPoint K)}
  have hw : IsClosed W := hs.isClosed_biUnion fun z _ => isClosed_rationalPoint z
  have hw' : Wᶜ.Nonempty := by
    obtain ⟨z, hz⟩ := hp.exists
    refine ⟨z.left (IsLocalRing.closedPoint K), ?_⟩
    intro h
    obtain ⟨y, hy, he⟩ := Set.mem_iUnion₂.mp h
    exact hy ((BorelPointContainment.rationalPoint_ext he : z = y) ▸ hz)
  have hne : (V ∩ Wᶜ).Nonempty := (hw.isOpen_compl.dense hw').inter_open_nonempty V ho hn
  obtain ⟨z, hz⟩ := exists_rationalPoint_mem (X := (𝕋).X) ⟨_, ho.inter hw.isOpen_compl⟩ hne
  refine ⟨z, hz.1, ?_⟩
  by_contra h
  exact hz.2 (Set.mem_iUnion₂.mpr ⟨z, h, rfl⟩)

/-- A constructible exceptional set avoided generically on each translate of one
cocharacter misses a nonempty open of the torus. -/
private theorem open_of_translates {T : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom T.X.hom] [LocallyOfFiniteType T.X.hom] (hT : IsSplitTorus T)
    (ν : 𝕋 ⟶ T) {C : Set T.X.left} (hc : IsConstructible C)
    (h : ∀ t : rationalPoints T, ∀ᶠ z in cofinite,
      (rationalPoints.map ν z * t).left (IsLocalRing.closedPoint K) ∉ C) :
    ∃ U : Set T.X.left, IsOpen U ∧ U.Nonempty ∧ U ⊆ Cᶜ := by
  have : IsIntegral T.X.left := hT.isIntegral
  have : IsAffine T.X.left := isAffine_of_isAffineHom T.X.hom
  have : IsLocallyNoetherian T.X.left := LocallyOfFiniteType.isLocallyNoetherian T.X.hom
  have : IsNoetherian T.X.left := AlgebraicGeometry.IsNoetherian.mk
  apply ClosedOrbit.exists_isOpen_subset_of_dense hc.compl
  rw [dense_iff_inter_open]
  intro V ho hn
  obtain ⟨t, ht⟩ := exists_rationalPoint_mem (X := T.X) ⟨V, ho⟩ hn
  let f := ν.hom.hom ≫ (GrpObj.mulRight (A := T.X) t).hom
  have hf (z : rationalPoints 𝕋) : z ≫ f = rationalPoints.map ν z * t := by
    unfold f
    rw [← Category.assoc]
    simp only [GrpObj.mulRight, Hom.mul_def, comp_lift_assoc,
      Category.comp_id, comp_toUnit_assoc]
    rfl
  have hne : (f.left ⁻¹' V).Nonempty := by
    refine ⟨(1 : rationalPoints 𝕋).left (IsLocalRing.closedPoint K), ?_⟩
    change ((1 : rationalPoints 𝕋) ≫ f).left (IsLocalRing.closedPoint K) ∈ V
    rw [hf, map_one, one_mul]
    exact ht
  obtain ⟨z, hz, hg⟩ := choose_scalar (ho.preimage f.left.continuous) hne (h t)
  refine ⟨_, ?_, hg⟩
  rw [← hf]
  exact hz

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] (N : NormChart α θ)

/-- A nonempty open of the pinned source torus gives strongly regular twisted elements. -/
private theorem regular_torus (ha : FiniteGeometricOuterOrder α) :
    N.RegularTorus := by
  obtain ⟨C, hc, he⟩ := N.bad_constructible
  have h (t : rationalPoints N.P.torus.toGrp) : ∀ᶠ z in cofinite,
      (rationalPoints.map (CommGroupScheme.groupHom N.principal) z * t).left
        (IsLocalRing.closedPoint K) ∉ C := by
    filter_upwards [N.generic_centralizer ha t] with z hz
    intro hbad
    obtain ⟨g, hg, hn⟩ := (he _).mp hbad
    exact hn (SubgroupFunctor.mem_range.mp
      (hz (Over.mk (𝟙 _)) ((mem_endomorphismFixedSubgroup _ g).mpr hg)))
  obtain ⟨U, hu, hn, hs⟩ := open_of_translates N.P.isSplitTorus
    (CommGroupScheme.groupHom N.principal) hc h
  refine ⟨U, hu, hn, fun t ht => N.regular_of_fixed t fun g hg => ?_⟩
  by_contra hng
  exact hs (ht ⟨IsLocalRing.closedPoint K, rfl⟩) ((he t).mpr ⟨g, hg, hng⟩)

end NormChart

/-- The strong norm locus on the endoscopic space has dense interior in the local topology. -/
theorem normDensity : NormDensityStatement.{u} := by
  intro F _ _ _ _ _ G H _ _ _ _ α θ N _ ha hH _
  apply N.dense_of_regularTorus hH.isConnectedReductive
  obtain ⟨n, hn, p, hp⟩ := ha
  exact N.chart.regular_torus (NormChart.geometric_order n hn p hp)

end Langlands.Endoscopy.SimultaneousTransfer
