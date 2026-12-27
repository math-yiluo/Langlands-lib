import Langlands.Endoscopy.Weighted.StableTorusMotion
import Langlands.BaseChange.ConcordantScalarTranslate

/-! # Rational stabilizer transport modulo the covering Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

section
variable {G H D : Type*} [Group G] [Group H] [Group D]
  [TopologicalSpace G] [TopologicalSpace H]

/-- A topological identification of two subgroups preserving projection
to a common group. -/
structure ProjectedEquiv (q : G →* D) (T U : Subgroup G) where
  e : T ≃ₜ* U
  proj : ∀ t, q (e t).val = q t.val

namespace ProjectedEquiv
variable {q : G →* D} {T U V : Subgroup G} (f : ProjectedEquiv q T U)

def symm : ProjectedEquiv q U T where
  e := f.e.symm
  proj u := by simpa only [f.e.apply_symm_apply] using (f.proj (f.e.symm u)).symm

def trans (g : ProjectedEquiv q U V) : ProjectedEquiv q T V where
  e := f.e.trans g.e
  proj t := (g.proj (f.e t)).trans (f.proj t)

private def onto [IsTopologicalGroup H] (j : G →* H) (hj : IsEmbedding j) (T : Subgroup G) (T' : Subgroup H)
    (hT : T'.comap j = T) (ht : T' ≤ j.range) : T ≃ₜ* T' :=
  let h : T.map j = T' := by rw [← hT, Subgroup.map_comap_eq, inf_eq_right.mpr ht]
  (BaseChange.subgroupMapContinuousMulEquiv j hj T).trans (BaseChange.subgroupContinuousMulEquivOfEq h)

/-- Transport in a Levi induces transport in an ambient group when both
ambient subgroups lie inside that Levi. -/
def ambient [IsTopologicalGroup H] {p : H →* D} {j : G →* H} (hj : IsEmbedding j)
    (f : ProjectedEquiv (p.comp j) T U) (T' U' : Subgroup H)
    (hT : T'.comap j = T) (ht : T' ≤ j.range)
    (hU : U'.comap j = U) (hu : U' ≤ j.range) : ProjectedEquiv p T' U' :=
  let l := onto j hj T T' hT ht
  let r := onto j hj U U' hU hu
  { e := (l.symm.trans f.e).trans r
    proj t := (f.proj (l.symm t)).trans (congrArg (fun x : T' => p x.val) (l.apply_symm_apply t)) }

include f in
theorem compact_le (M : Subgroup T) (N : Subgroup U) (hm : IsCompact (M : Set T))
    (hn : ∀ W : Subgroup U, IsCompact (W : Set U) → W ≤ N) :
    (M.map T.subtype).map q ≤ (N.map U.subtype).map q := by
  have h : M.map f.e.toMulEquiv.toMonoidHom ≤ N := hn _ (by
    rw [Subgroup.coe_map]
    exact hm.image f.e.continuous)
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  exact ⟨_, ⟨f.e t, h ⟨t, ht, rfl⟩, rfl⟩, f.proj t⟩

include f in
theorem compact_eq (M : Subgroup T) (N : Subgroup U) (hm : IsCompact (M : Set T))
    (hM : ∀ W : Subgroup T, IsCompact (W : Set T) → W ≤ M) (hn : IsCompact (N : Set U))
    (hN : ∀ W : Subgroup U, IsCompact (W : Set U) → W ≤ N) :
    (M.map T.subtype).map q = (N.map U.subtype).map q :=
  le_antisymm (f.compact_le M N hm hN) (f.symm.compact_le N M hn hM)

end ProjectedEquiv
end

namespace ShiftedClass
open GroupScheme RationalLie GeometricLie LeviCoverIndexProof StableOrbit Nonstandard LocalDuality
  Langlands.AlgebraicGeometry.PointTopology MulAction
open scoped GroupScheme.Lie.FieldLie RationalLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {p : DiagramPinned F (SeparableClosure F)} {X : p.lie} (B : ShiftedClass p X)
  [IsAffine p.group.X.left] [IsAffine B.n.group.X.left]
  {A : Type} [CommGroup A] [MulDistribMulAction (SeparableClosure F ≃ₐ[F] SeparableClosure F) A]
  (d : LieOrbitFactor (Points (SeparableClosure F) p.group) (extend (SeparableClosure F) p.group X) A)
  {D : Type*} [Group D] (q : rationalPoints B.n.group →* D) (hq : B.π.range ≤ q.ker)

local notation "Ω" => SeparableClosure F

local instance pointTop {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left] :
    TopologicalSpace (rationalPoints M) := rationalPointTopology F M.X

omit [IsAffine p.group.X.left] [IsAffine B.n.group.X.left]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem exists_lower_transporter (y : B.n.lie) (hy : y ∈ B.locus) :
    ∃ g : Transporter (Points Ω p.group) (extend Ω p.group X),
      B.coverMap g.val • (extend Ω B.n.group B.basePoint).val = (extend Ω B.n.group y).val := by
  obtain ⟨Y, ⟨g, hg⟩, rfl⟩ := B.shift_bij.surjOn hy
  have he : g • (extend Ω p.group X).val = (extend Ω p.group Y).val := hg
  refine ⟨⟨g, by rw [he]; exact (extend Ω p.group Y).property⟩, ?_⟩
  obtain ⟨_, _, hz⟩ := B.transports
  change adjoint B.n.group Ω (g ≫ B.D.f.hom.hom)
    (lieKernelMapLinear B.n.group (Algebra.ofId F Ω) (Lie.targetMapLinear B.D.f F X + B.Z)) =
    lieKernelMapLinear B.n.group (Algebra.ofId F Ω) (Lie.targetMapLinear B.D.f F Y + B.Z)
  change adjoint p.group Ω g (lieKernelMapLinear p.group (Algebra.ofId F Ω) X) =
    lieKernelMapLinear p.group (Algebra.ofId F Ω) Y at he
  rw [map_add, lieKernelMapLinear_targetMapLinear, map_add, hz.2,
    DiagramLieCoverClass.adjoint_target, he, map_add, lieKernelMapLinear_targetMapLinear]

include d hq in
theorem projected_of_base (y : B.n.lie) (hy : y ∈ B.locus) :
    Nonempty (ProjectedEquiv q (stabilizer (rationalPoints B.n.group) B.basePoint)
      (stabilizer (rationalPoints B.n.group) y)) := by
  obtain ⟨g, hg⟩ := B.exists_lower_transporter y hy
  have hab : ∀ a ∈ B.lower d, ∀ b ∈ B.lower d, Commute a b := by
    intro a ha b hb
    exact congrArg Subtype.val (mul_comm (⟨a, ha⟩ : B.lower d) ⟨b, hb⟩)
  obtain ⟨e, he⟩ := StableTorusMotion.stabilizerEquiv (B.coverMap g.val) hg hab
  refine ⟨e, fun t => ?_⟩
  obtain ⟨c, hc⟩ := B.stable_lift d g t.val ((StableTorusMotion.stabilizer_iff _ _).mpr t.property)
  have ht : (e t).val = B.π c * t.val :=
    pointExtend_injective (K := Ω) _ ((he t).trans hc.symm)
  have hc' : q (B.π c) = 1 := hq ⟨c, rfl⟩
  rw [ht, map_mul, hc', one_mul]

include d hq in
/-- Within one shifted stable class, the rational torus isomorphism
preserves every projection killing the rational covering Levi. -/
theorem projected_equiv (x y : B.n.lie) (hx : x ∈ B.locus) (hy : y ∈ B.locus) :
    Nonempty (ProjectedEquiv q (stabilizer (rationalPoints B.n.group) x)
      (stabilizer (rationalPoints B.n.group) y)) := by
  obtain ⟨l⟩ := B.projected_of_base d q hq x hx
  obtain ⟨r⟩ := B.projected_of_base d q hq y hy
  exact ⟨l.symm.trans r⟩

end ShiftedClass
end Langlands.Endoscopy.Weighted
