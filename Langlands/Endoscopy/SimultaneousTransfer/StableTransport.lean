import Langlands.Endoscopy.SimultaneousTransfer.StableRepresentatives
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance
import Langlands.GroupScheme.Rational.ScalarExtensionTopology
import Langlands.AlgebraicGeometry.PointTopology.AffineSchemeCoefficientProofs
import Langlands.Galois.Local.AbsoluteDefinitions

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology GaloisPointComparison
open scoped PointInstances
open StableRepresentatives
universe u
namespace RegularSlice
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] {J : GroupScheme (Spec (CommRingCat.of F))}
  {φ : J ≅ J}
local notation "K" => AlgebraicClosure F
local notation "JK" => baseChanged F (AlgebraicClosure F) J
local notation "up" => rationalExtend F (AlgebraicClosure F) J
local notation "gal" => rationalConjugate F (AlgebraicClosure F) J
local notation "BC" => GroupScheme.baseChange (baseMap F (AlgebraicClosure F))

/-- Two regular points in a translate of the same twisted centralizer. -/
def Same (p q : Regular φ) : Prop := q.val * p.val⁻¹ ∈ (rationalTwist φ).centralizer p.val

private theorem geom_comm (p : Regular φ) {x y : rationalPoints JK}
    (hx : (twistK φ).conj x (up p.val) = up p.val)
    (hy : (twistK φ).conj y (up p.val) = up p.val) : Commute x y := by
  obtain ⟨m⟩ := p.property
  obtain ⟨a, rfl⟩ := mem_range_of_fixed m.represents _ ((conj_eq_self_iff _ _ _).mp hx)
  obtain ⟨b, rfl⟩ := mem_range_of_fixed m.represents _ ((conj_eq_self_iff _ _ _).mp hy)
  let Z : CommGroupScheme (Spec (CommRingCat.of F)) := { m.Z with comm := m.commutative }
  have : IsCommMonObj ((BC).obj m.Z).X :=
    ((CommGroupScheme.baseChange (baseMap F K)).obj Z).comm
  exact (Commute.all a b).map (rationalPoints.map ((BC).map m.i))

private theorem fixes_mul {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
    {x d p : rationalPoints G} (hc : Commute x d) (hx : (rationalTwist θ).conj x p = p) :
    (rationalTwist θ).conj x (d * p) = d * p := by
  change x⁻¹ * (d * p) * _ = _
  rw [← mul_assoc, hc.inv_left.eq, mul_assoc, mul_assoc, ← mul_assoc x⁻¹ p]
  exact congrArg (d * ·) hx

private theorem geom_le (p q : Regular φ) (h : (twistK φ).conj
    (up q.val * (up p.val)⁻¹) (up p.val) = up p.val) :
    (twistK φ).centralizer (up p.val) ≤ (twistK φ).centralizer (up q.val) := by
  intro x hx
  have hh := fixes_mul (θ := (BC).mapIso φ) (geom_comm p hx h) hx
  rw [inv_mul_cancel_right] at hh
  exact hh

variable {p q : Regular φ}

theorem Same.stabilizer (h : Same p q) :
    (twistK φ).centralizer (up p.val) = (twistK φ).centralizer (up q.val) := by
  have hd : up q.val * (up p.val)⁻¹ ∈ (twistK φ).centralizer (up p.val) := by
    rw [← map_inv, ← map_mul]
    change (twistK φ).conj _ _ = _
    rw [← conj_ext, show (rationalTwist φ).conj _ _ = _ from h]
  have hl := geom_le p q hd
  refine le_antisymm hl (geom_le q p ?_)
  have ht := ((twistK φ).centralizer _).inv_mem (hl hd)
  rw [mul_inv_rev, inv_inv] at ht
  exact ht

theorem Same.rational [IsAffineHom J.X.hom] (h : Same p q) :
    (rationalTwist φ).centralizer p.val = (rationalTwist φ).centralizer q.val := by
  have aux (r : Regular φ) (x : rationalPoints J) : x ∈ (rationalTwist φ).centralizer r.val ↔
      up x ∈ (twistK φ).centralizer (up r.val) := by
    change (rationalTwist φ).conj x r.val = r.val ↔ (twistK φ).conj _ _ = _
    rw [← conj_ext, ext_injective.eq_iff]
  exact Subgroup.ext fun x => by rw [aux p, aux q, h.stabilizer]

theorem Same.symm [IsAffineHom J.X.hom] (h : Same p q) : Same q p := by
  have hh := ((rationalTwist φ).centralizer p.val).inv_mem h
  rw [mul_inv_rev, inv_inv, h.rational] at hh
  exact hh

private theorem conj_iff {G X : Type*} [Group G] (B : TwistedSpace G X) (p : X) (x y : G) :
    B.conj x p = B.conj y p ↔ x * y⁻¹ ∈ B.centralizer p := by
  change _ ↔ B.conj _ _ = _
  rw [TwistedSpace.conj_mul]
  constructor
  · intro h
    rw [h, ← TwistedSpace.conj_mul, mul_inv_cancel]
    exact (B.centralizer _).one_mem
  · intro h
    have he := congrArg (B.conj y) h
    rw [← TwistedSpace.conj_mul, inv_mul_cancel] at he
    have ho : B.conj 1 (B.conj x p) = B.conj x p := (B.centralizer _).one_mem
    rw [ho] at he
    exact he

theorem Same.equations (h : Same p q) (x y : rationalPoints JK) :
    (twistK φ).conj x (up p.val) = (twistK φ).conj y (up p.val) ↔
    (twistK φ).conj x (up q.val) = (twistK φ).conj y (up q.val) := by
  rw [conj_iff, conj_iff (twistK φ) (up q.val), h.stabilizer]

variable [IsAffineHom J.X.hom] [CharZero F]

/-- The Galois descent condition for a geometric conjugate depends only on the stabilizer. -/
theorem transport (hJ : IsConnectedReductive J) (hφ : GeometricallyInner φ)
    {r : rationalPoints J} {x : rationalPoints JK}
    (hx : (twistK φ).conj x (up p.val) = up r)
    (h : Same p q) :
    ∃ s : Regular φ, (twistK φ).conj x (up q.val) = up s.val ∧
      s.val * r⁻¹ ∈ (rationalTwist φ).centralizer r := by
  have fix : ∀ σ, gal σ ((twistK φ).conj x (up q.val)) = (twistK φ).conj x (up q.val) := by
    intro σ
    rw [gal_conj, rationalConjugate_rationalExtend, conj_iff, ← h.stabilizer, ← conj_iff,
      conj_gal_eq φ hx σ, hx]
  obtain ⟨s, hs⟩ := TorusTransporter.exists_rationalExtend_of_fixed F K (G := J) _ fix
  obtain ⟨m⟩ := q.property
  have geo : geometricConjugate φ q.val s := (geometricConjugate_iff _ _ _).mpr ⟨x, hs.symm⟩
  refine ⟨⟨s, regular_of_geometric hJ m (full_torus hJ hφ m) geo⟩, hs.symm, ?_⟩
  change (rationalTwist φ).conj (s * r⁻¹) r = r
  apply ext_injective
  rw [conj_ext, map_mul, map_inv, hs, ← hx, ← TwistedSpace.conj_mul, conj_iff]
  have eq : x * ((twistK φ).conj x (up q.val) * ((twistK φ).conj x (up p.val))⁻¹) * x⁻¹ =
      up (q.val * p.val⁻¹) := by
    rw [twistK_conj, twistK_conj, map_mul, map_inv]
    group
  rw [eq]
  change (twistK φ).conj _ _ = _
  rw [← conj_ext, show (rationalTwist φ).conj _ _ = _ from h]

omit [IsAffineHom J.X.hom] [CharZero F] in
/-- Extension to a topological field containing the ground field as a closed subfield. -/
theorem closed_extend {L : Type u} [Field L] [Algebra F L]
    [TopologicalSpace F] [TopologicalSpace L] [IsTopologicalRing L] [IsAffine J.X.left]
    (hf : IsClosedEmbedding (algebraMap F L)) :
    letI : IsAffine (baseChanged F L J).X.left := by
      change IsAffine (CategoryTheory.Limits.pullback J.X.hom (baseMap F L)); infer_instance
    letI : TopologicalSpace (rationalPoints J) := rationalPointTopology F J.X
    letI : TopologicalSpace (rationalPoints (baseChanged F L J)) :=
      rationalPointTopology L (baseChanged F L J).X
    IsClosedEmbedding (rationalExtend F L J) := by
  have : IsAffine (baseChanged F L J).X.left := by
    change IsAffine (CategoryTheory.Limits.pullback J.X.hom (baseMap F L)); infer_instance
  let : TopologicalSpace (rationalPoints J) := rationalPointTopology F J.X
  let : TopologicalSpace (rationalPoints (baseChanged F L J)) :=
    rationalPointTopology L (baseChanged F L J).X
  let : TopologicalSpace (J.affinePoints (CommAlgCat.of F L)) := J.affinePointsTopologicalSpace _
  let e := baseChangeCoeffContinuousMulEquiv F L J
  apply IsClosedEmbedding.of_comp e.toHomeomorph.isEmbedding
  apply IsClosedEmbedding.of_comp (J.affinePointsRingPointHomeomorph (CommAlgCat.of F L)).isEmbedding
  have hh := (affineSchemeCoefficientEmbeddings_proof F F L J.X (Algebra.ofId F L)).2 hf
  convert! hh.comp (rationalPointHomeomorph F J.X).isClosedEmbedding using 1
  funext x
  simp only [Function.comp_apply]
  refine (J.affinePointsRingPointHomeomorph_apply (CommAlgCat.of F L) _).trans ?_
  change baseChangeCoeffEquiv F L J (rationalExtend F L J x) = _
  rw [baseChangeCoeffEquiv_rationalExtend, rationalCoeffEquiv_eq]
  rfl

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]

omit [IsAffineHom J.X.hom] [CharZero F] in
private theorem near_conj {r : rationalPoints J} {x : rationalPoints JK}
    (hx : (twistK φ).conj x (up p.val) = up r) {U : Set (rationalPoints J)} (hU : U ∈ 𝓝 r) :
    ∀ᶠ y in 𝓝 p.val, ∀ s, (twistK φ).conj x (up y) = up s → s ∈ U := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  have : NonarchimedeanRing F := by
    convert! ValuativeRel.nonarchimedeanRing F using 1
    exact Valuation.toTopologicalSpace_eq (ValuativeRel.valuation F)
  let := spectralNorm.normedField F K
  let := spectralNorm.normedAlgebra F K
  have : IsAffine (JK).X.left := by
    change IsAffine (CategoryTheory.Limits.pullback J.X.hom (baseMap F K)); infer_instance
  have : LocallyOfFiniteType (JK).X.hom := by
    change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd J.X.hom (baseMap F K))
    infer_instance
  let : TopologicalSpace (rationalPoints JK) := rationalPointTopology K (JK).X
  have := rationalPoint_isTopologicalGroup K JK
  have he := closed_extend (J := J) (algebraMap_isometry F K).isClosedEmbedding
  obtain ⟨V, hv, hvU⟩ := (he.isInducing.nhds_eq_comap r ▸ hU : U ∈ comap up (𝓝 (up r)))
  have hc : Continuous (fun y => (twistK φ).conj x (up y)) :=
    (continuous_const.mul he.continuous).mul continuous_const
  rw [← hx] at hv
  filter_upwards [(hc.tendsto _).eventually hv] with y hy
  intro s hs
  exact hvU (show up s ∈ V by rwa [← hs])

/-- Local constancy along the torus slices passes to the sum on a stable class. -/
theorem sum_near {M : Type*} [AddCommMonoid M] (hJ : IsConnectedReductive J)
    (hφ : GeometricallyInner φ) (f : Regular φ → M)
    (hinv : ∀ r s : Regular φ, ∀ g, (rationalTwist φ).conj g r.val = s.val → f r = f s)
    (hloc : ∀ r : Regular φ, ∀ᶠ y in 𝓝 r.val, ∀ s : Regular φ,
      s.val = y → Same r s → f s = f r) (R : StableRepresentatives φ p) :
    ∀ᶠ y in 𝓝 p.val, ∀ q : Regular φ, q.val = y → Same p q →
      ∀ T : StableRepresentatives φ q, ∑ r ∈ R.reps, f r = ∑ t ∈ T.reps, f t := by
  have hall : ∀ᶠ y in 𝓝 p.val, ∀ r ∈ R.reps, ∀ q : Regular φ, q.val = y → Same p q →
      ∃ (x : rationalPoints JK) (s : Regular φ), (twistK φ).conj x (up p.val) = up r.val ∧
        (twistK φ).conj x (up q.val) = up s.val ∧ f r = f s := by
    rw [eventually_all_finset]
    intro r hr
    obtain ⟨x, hx⟩ := (geometricConjugate_iff _ _ _).mp (R.stable r hr)
    filter_upwards [near_conj (p := p) hx (U := {z | ∀ s : Regular φ,
      s.val = z → Same r s → f s = f r}) (hloc r)] with y hy
    rintro q rfl h
    obtain ⟨s, hs, hsr⟩ := transport hJ hφ hx h
    exact ⟨x, s, hx, hs, (hy s.val hs s rfl hsr).symm⟩
  filter_upwards [hall] with y hy
  rintro q rfl h T
  have matchRep (r : Regular φ) (hr : r ∈ R.reps) :
      ∃ t ∈ T.reps, ∃ (x : rationalPoints JK) (g : rationalPoints J),
        (twistK φ).conj x (up p.val) = up r.val ∧
        (twistK φ).conj x (up q.val) = up ((rationalTwist φ).conj g t.val) ∧ f r = f t := by
    obtain ⟨x, s, hx, hs, he⟩ := hy r hr q rfl h
    obtain ⟨t, ht, g, hg⟩ := T.covers s.val ((geometricConjugate_iff _ _ _).mpr ⟨x, hs⟩)
    exact ⟨t, ht, x, g, hx, by rw [hg, hs], he.trans (hinv t s g hg).symm⟩
  choose t ht x g hx hg he using matchRep
  refine Finset.sum_bij t ht ?_ ?_ he
  · intro r hr a ha eq
    let b := (g r hr)⁻¹ * g a ha
    apply R.unique r hr a ha b
    apply ext_injective
    rw [conj_ext, ← hx r hr, ← hx a ha, ← TwistedSpace.conj_mul, h.equations,
      TwistedSpace.conj_mul, hg, hg a ha, ← conj_ext, ← TwistedSpace.conj_mul,
      show g r hr * b = g a ha from mul_inv_cancel_left _ _, eq]
  · intro u hu
    obtain ⟨z, hz⟩ := (geometricConjugate_iff _ _ _).mp (T.stable u hu)
    obtain ⟨v, hv, _⟩ := transport hJ hφ hz h.symm
    obtain ⟨r, hr, b, hb⟩ := R.covers v.val ((geometricConjugate_iff _ _ _).mpr ⟨z, hv⟩)
    refine ⟨r, hr, T.unique _ (ht r hr) u hu (g r hr * b) ?_⟩
    apply ext_injective
    rw [TwistedSpace.conj_mul, conj_ext, ← hg, ← hz, ← TwistedSpace.conj_mul,
      ← h.equations, TwistedSpace.conj_mul, hx, ← conj_ext, hb, hv]

end RegularSlice
end Langlands.Endoscopy.SimultaneousTransfer
