import Langlands.Endoscopy.Weighted.DiagramCompactTorus
import Langlands.Endoscopy.Weighted.DiagramGeometricClassProof
import Langlands.Endoscopy.Weighted.FacetSubsystemChartProof
import Langlands.Endoscopy.Weighted.FixedLeviCentralizerProof
import Langlands.Endoscopy.Weighted.JordanNeutral
import Langlands.GroupScheme.Descent.GaloisInvariantClosedSubgroups
import Langlands.GroupScheme.Torus.MaximalDescent
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardProof
import Langlands.GroupScheme.Torus.FrobeniusConjugate
import Langlands.GroupScheme.CocharacterTransportNaturality
import Langlands.GroupScheme.Rational.UnipotentRadicalGalois
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.AlgebraicGaloisPointDescent
import Langlands.GroupScheme.Torus.ExistenceProof
import Langlands.GroupScheme.Reductive.SpecialLinearTorus

/-! # Proof of the rational torus of the compact endoscopic element -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField GaloisPointComparison
  Langlands.AlgebraicGeometry.PointTopology

namespace DiagramCompactTorusProof

/-! ### Ranges of subgroup inclusions -/

section Range

variable {S : Scheme} {T T' G : GroupScheme S}

/-- A factorization through a second inclusion bounds the range. -/
theorem range_le_of_comp {i₁ : T ⟶ G} {i₂ : T' ⟶ G} (a : T ⟶ T') (h : a ≫ i₂ = i₁) :
    SubgroupFunctor.range i₁ ≤ SubgroupFunctor.range i₂ := by
  rw [SubgroupFunctor.le_def]
  intro U x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.1 hx
  exact SubgroupFunctor.mem_range.2 ⟨y ≫ a.hom.hom, by rw [← h, Grp.comp_hom_hom, Category.assoc]⟩

end Range

section SepClosed

variable {K : Type} [Field K] [IsSepClosed K] {T T' G : GroupScheme (Spec (CommRingCat.of K))}

/-- Over a separably closed field, two closed smooth subgroups with the same rational
points have the same range on every test scheme. -/
theorem range_eq_of_rationalPoints [Smooth T.X.hom] [Smooth T'.X.hom] {i₁ : T ⟶ G}
    {i₂ : T' ⟶ G} (h₁ : IsClosedSubgroup i₁) (h₂ : IsClosedSubgroup i₂)
    (h : Set.range (rationalPoints.map i₁) = Set.range (rationalPoints.map i₂)) :
    SubgroupFunctor.range i₁ = SubgroupFunctor.range i₂ := by
  apply le_antisymm
  · obtain ⟨a, ha⟩ := exists_factor_of_rationalPoints_of_isSepClosed i₁ h₂ (fun x => by
      obtain ⟨y, hy⟩ := h.le ⟨x, rfl⟩
      exact ⟨y, by rw [← rationalPoints.map_apply, ← rationalPoints.map_apply, hy]⟩)
    exact range_le_of_comp a ha
  · obtain ⟨a, ha⟩ := exists_factor_of_rationalPoints_of_isSepClosed i₂ h₁ (fun x => by
      obtain ⟨y, hy⟩ := h.ge ⟨x, rfl⟩
      exact ⟨y, by rw [← rationalPoints.map_apply, ← rationalPoints.map_apply, hy]⟩)
    exact range_le_of_comp a ha

end SepClosed

/-! ### Galois translates of a conjugated torus -/

section Galois

variable {F : Type} [Field F]

local notation "K" => SeparableClosure F
local notation "A" => CommAlgCat.of F (SeparableClosure F)
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

/-- The Galois translate of a base-changed inclusion followed by an inner automorphism. -/
theorem radicalGaloisHom_conj {H T : GroupScheme (Spec (CommRingCat.of F))} (u : T ⟶ H)
    (t : rationalPoints ((𝔹).obj H)) (σ : K ≃ₐ[F] K) :
    radicalGaloisHom ((𝔹).map u ≫ (((𝔹).obj H).innerIso t).hom) σ =
      (descentBaseChangeIso (algebraBaseMap F K) (galoisBaseMap F K σ)
          (galoisBaseMap_over F K σ) T).hom ≫ (𝔹).map u ≫
        (((𝔹).obj H).innerIso (descentBasePoint (algebraBaseMap F K) (galoisBaseMap F K σ)
          (galoisBaseMap_over F K σ) H t)).hom := by
  unfold radicalGaloisHom
  rw [Functor.map_comp, Category.assoc, descentBasePoint_innerIso, ← Category.assoc,
    descentBaseChangeIso_naturality, Category.assoc]

/-- The Galois descent base point has the Galois-translated coefficient point. -/
theorem baseChangeCoeffEquiv_descentBasePoint (H : GroupScheme (Spec (CommRingCat.of F)))
    (t : rationalPoints ((𝔹).obj H)) (σ : K ≃ₐ[F] K) :
    baseChangeCoeffEquiv F K H (descentBasePoint (algebraBaseMap F K) (galoisBaseMap F K σ)
      (galoisBaseMap_over F K σ) H t) = σ • baseChangeCoeffEquiv F K H t := by
  apply Over.OverMorphism.ext
  change (baseChangeCoeffEquiv F K H _).left = galoisBaseMap F K σ ≫
    (baseChangeCoeffEquiv F K H t).left
  rw [baseChangeCoeffEquiv_left, baseChangeCoeffEquiv_left]
  exact descentBasePoint_fst _ _ _ _ _

/-- Homomorphisms commute with the Galois action on separable-closure points. -/
theorem affinePointsTarget_smul {G H : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ H)
    (σ : K ≃ₐ[F] K) (x : G.affinePoints A) :
    G.affinePointsTarget f A (σ • x) = σ • G.affinePointsTarget f A x := by
  change (_ ≫ x) ≫ f.hom.hom = _ ≫ x ≫ f.hom.hom
  rw [Category.assoc]

/-- On coefficient points, a base-changed inclusion followed by an inner automorphism
is conjugation of the original inclusion. -/
theorem baseChangeCoeffEquiv_conj {H T : GroupScheme (Spec (CommRingCat.of F))} (u : T ⟶ H)
    (t : rationalPoints ((𝔹).obj H)) (x : rationalPoints ((𝔹).obj T)) :
    baseChangeCoeffEquiv F K H
        (rationalPoints.map ((𝔹).map u ≫ (((𝔹).obj H).innerIso t).hom) x) =
      MulAut.conj (baseChangeCoeffEquiv F K H t)
        (T.affinePointsTarget u A (baseChangeCoeffEquiv F K T x)) := by
  rw [rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc, ← rationalPoints.map_apply,
    ← rationalPoints.map_apply, rationalPoints_map_innerIso]
  change baseChangeCoeffEquiv F K H (t * _ * t⁻¹) = _
  rw [map_mul, map_mul, map_inv, baseChangeCoeffEquiv_map]
  rfl

end Galois

/-! ### Centralizers of a toral point -/

section Abstract

variable {L M Γ : Type*} [Group L] [Group M] [Group Γ] [MulDistribMulAction Γ L]
  [MulDistribMulAction Γ M]

/-- If `σ` moves `g` by a central factor, it preserves the centralizer of `g`. -/
theorem smul_mem_centralizer {g c x : L} (σ : Γ) (hc : c ∈ Subgroup.center L)
    (hg : σ • g = c * g) (hx : x ∈ Subgroup.centralizer ({g} : Set L)) :
    σ • x ∈ Subgroup.centralizer ({g} : Set L) := by
  rw [Subgroup.mem_centralizer_singleton_iff] at hx ⊢
  have h1 : σ • (x * g) = σ • (g * x) := by rw [hx]
  rw [smul_mul', smul_mul', hg] at h1
  have hc' := Subgroup.mem_center_iff.mp hc (σ • x)
  rw [← mul_assoc, hc', mul_assoc, mul_assoc] at h1
  exact mul_left_cancel h1

/-- A centralizer that is the conjugate by `h` of an equivariant image is also the conjugate
by every Galois translate of `h`. -/
theorem map_conj_smul (φ : M →* L) (hφ : ∀ (σ : Γ) m, φ (σ • m) = σ • φ m) {g h : L}
    (hZ : ∀ σ : Γ, ∃ c ∈ Subgroup.center L, σ • g = c * g)
    (heq : Subgroup.centralizer ({g} : Set L) = φ.range.map (MulAut.conj h).toMonoidHom)
    (σ : Γ) :
    φ.range.map (MulAut.conj (σ • h)).toMonoidHom = Subgroup.centralizer ({g} : Set L) := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    obtain ⟨c, hc, hg⟩ := hZ σ
    have hm : h * φ (σ⁻¹ • m) * h⁻¹ ∈ Subgroup.centralizer ({g} : Set L) := by
      rw [heq]
      exact ⟨_, ⟨σ⁻¹ • m, rfl⟩, rfl⟩
    have he : MulAut.conj (σ • h) (φ m) = σ • (h * φ (σ⁻¹ • m) * h⁻¹) := by
      rw [smul_mul', smul_mul', smul_inv', hφ, smul_inv_smul]
      rfl
    change MulAut.conj (σ • h) (φ m) ∈ _
    rw [he]
    exact smul_mem_centralizer σ hc hg hm
  · intro x hx
    obtain ⟨c, hc, hg⟩ := hZ σ⁻¹
    have hy := smul_mem_centralizer σ⁻¹ hc hg hx
    rw [heq] at hy
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := hy
    refine ⟨φ (σ • m), ⟨σ • m, rfl⟩, ?_⟩
    have hx' : x = σ • (σ⁻¹ • x) := (smul_inv_smul σ x).symm
    rw [hx', ← hm, hφ]
    change σ • h * σ • φ m * (σ • h)⁻¹ = σ • (h * φ m * h⁻¹)
    rw [smul_mul', smul_mul', smul_inv']

end Abstract

section Centralizer

variable {F : Type} [Field F] [CharZero F]

local notation "K" => SeparableClosure F
local notation "A" => CommAlgCat.of F (SeparableClosure F)

/-- With a commutative centralizer, the centralizer of a point of a conjugate maximal torus is
that conjugate torus. -/
theorem centralizer_eq {H : GroupScheme (Spec (CommRingCat.of F))} (redH : IsConnectedReductive H)
    {U : CommGroupScheme (Spec (CommRingCat.of F))} {u : U.toGrp ⟶ H} (hu : IsMaximalTorus u)
    {gamma h : H.affinePoints A} {t : affinePoints U.toGrp A}
    (hg : gamma = MulAut.conj h (affinePointsTarget U.toGrp u A t))
    (hc : IsMulCommutative (Subgroup.centralizer ({gamma} : Set (H.affinePoints A)))) :
    Subgroup.centralizer ({gamma} : Set (H.affinePoints A)) =
      (affinePointsTarget U.toGrp u A).range.map (MulAut.conj h).toMonoidHom := by
  have := DiagramGeometricClassProof.infinite_separableClosure (k := F)
  set φ := affinePointsTarget U.toGrp u A
  have hle : φ.range.map (MulAut.conj h).toMonoidHom ≤
      Subgroup.centralizer ({gamma} : Set (H.affinePoints A)) := by
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    rw [Subgroup.mem_centralizer_singleton_iff, hg]
    have hst : φ s * φ t = φ t * φ s := by
      rw [← map_mul, ← map_mul, DiagramGeometricClassProof.points_mul_comm U s t]
    change h * φ s * h⁻¹ * (h * φ t * h⁻¹) = h * φ t * h⁻¹ * (h * φ s * h⁻¹)
    calc h * φ s * h⁻¹ * (h * φ t * h⁻¹) = h * (φ s * φ t) * h⁻¹ := by group
      _ = h * (φ t * φ s) * h⁻¹ := by rw [hst]
      _ = h * φ t * h⁻¹ * (h * φ s * h⁻¹) := by group
  refine le_antisymm ?_ hle
  intro x hx
  have hcomm : ∀ z, (h⁻¹ * x * h) * φ z = φ z * (h⁻¹ * x * h) := by
    intro z
    have hz : h * φ z * h⁻¹ ∈ Subgroup.centralizer ({gamma} : Set (H.affinePoints A)) :=
      hle ⟨_, ⟨z, rfl⟩, rfl⟩
    have hxz := congrArg Subtype.val (hc.is_comm.comm ⟨x, hx⟩ ⟨_, hz⟩)
    change x * (h * φ z * h⁻¹) = h * φ z * h⁻¹ * x at hxz
    calc (h⁻¹ * x * h) * φ z = h⁻¹ * (x * (h * φ z * h⁻¹)) * h := by group
      _ = h⁻¹ * (h * φ z * h⁻¹ * x) * h := by rw [hxz]
      _ = φ z * (h⁻¹ * x * h) := by group
  obtain ⟨w, hw⟩ := DiagramGeometricClassProof.mem_range_of_commute redH u hu _ hcomm
  refine ⟨φ w, ⟨w, rfl⟩, ?_⟩
  change h * φ w * h⁻¹ = x
  rw [hw]
  group

end Centralizer

/-! ### The geometric torus and its descent -/

section Geometric

variable {F : Type} [Field F] [CharZero F]

local notation "K" => SeparableClosure F
local notation "A" => CommAlgCat.of F (SeparableClosure F)
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

omit [CharZero F] in
/-- The rational points of a conjugated base-changed inclusion, in coefficient points. -/
theorem range_rationalPoints_conj {H T : GroupScheme (Spec (CommRingCat.of F))} (u : T ⟶ H)
    (t : rationalPoints ((𝔹).obj H)) :
    Set.range (rationalPoints.map ((𝔹).map u ≫ (((𝔹).obj H).innerIso t).hom)) =
      baseChangeCoeffEquiv F K H ⁻¹' ((T.affinePointsTarget u A).range.map
        (MulAut.conj (baseChangeCoeffEquiv F K H t)).toMonoidHom : Set (H.affinePoints A)) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [Set.mem_preimage, baseChangeCoeffEquiv_conj]
    exact ⟨_, ⟨_, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, rfl⟩, hz⟩
    refine ⟨(baseChangeCoeffEquiv F K T).symm z, ?_⟩
    apply (baseChangeCoeffEquiv F K H).injective
    rw [baseChangeCoeffEquiv_conj, MulEquiv.apply_symm_apply]
    exact hz

omit [CharZero F] in
/-- The conjugated geometric torus is invariant under every Galois translate. -/
theorem galois_range_eq {H : GroupScheme (Spec (CommRingCat.of F))}
    {U : CommGroupScheme (Spec (CommRingCat.of F))} {u : U.toGrp ⟶ H} (hu : IsMaximalTorus u)
    {gamma : H.affinePoints A} (t : rationalPoints ((𝔹).obj H))
    (heq : Subgroup.centralizer ({gamma} : Set (H.affinePoints A)) =
      (affinePointsTarget U.toGrp u A).range.map
        (MulAut.conj (baseChangeCoeffEquiv F K H t)).toMonoidHom)
    (hZ : ∀ σ : K ≃ₐ[F] K, ∃ c ∈ Subgroup.center (H.affinePoints A), σ • gamma = c * gamma)
    (σ : K ≃ₐ[F] K) :
    SubgroupFunctor.range (radicalGaloisHom ((𝔹).map u ≫ (((𝔹).obj H).innerIso t).hom) σ) =
      SubgroupFunctor.range ((𝔹).map u ≫ (((𝔹).obj H).innerIso t).hom) := by
  rw [radicalGaloisHom_conj, SubgroupFunctor.range_iso_comp]
  have hT : IsTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U).toGrp :=
    (isSplitTorus_baseChange_separableClosure hu.1).isTorus
  have : Smooth ((𝔹).obj U.toGrp).X.hom := hT.isConnectedReductive_of_fieldSplitting.smooth
  have hcl : IsClosedSubgroup ((𝔹).map u) := hu.2.1.baseChange _
  apply range_eq_of_rationalPoints (hcl.comp_iso _) (hcl.comp_iso _)
  rw [range_rationalPoints_conj, range_rationalPoints_conj,
    baseChangeCoeffEquiv_descentBasePoint,
    map_conj_smul _ (fun σ m => affinePointsTarget_smul u σ m) hZ heq σ, heq]

/-- The Galois-invariant conjugated maximal torus descends to a rational maximal torus. -/
theorem exists_descent {H : GroupScheme (Spec (CommRingCat.of F))} (redH : IsConnectedReductive H)
    {U : CommGroupScheme (Spec (CommRingCat.of F))} {u : U.toGrp ⟶ H} (hu : IsMaximalTorus u)
    {gamma : H.affinePoints A} (t : rationalPoints ((𝔹).obj H))
    (heq : Subgroup.centralizer ({gamma} : Set (H.affinePoints A)) =
      (affinePointsTarget U.toGrp u A).range.map
        (MulAut.conj (baseChangeCoeffEquiv F K H t)).toMonoidHom)
    (hZ : ∀ σ : K ≃ₐ[F] K, ∃ c ∈ Subgroup.center (H.affinePoints A), σ • gamma = c * gamma) :
    ∃ (R : CommGroupScheme (Spec (CommRingCat.of F))) (j : R.toGrp ⟶ H)
      (e : (𝔹).obj R.toGrp ≅ (𝔹).obj U.toGrp), IsMaximalTorus j ∧
        (𝔹).map j = e.hom ≫ (𝔹).map u ≫ (((𝔹).obj H).innerIso t).hom := by
  have : Smooth H.X.hom := redH.smooth
  have : IsAffineHom H.X.hom := redH.isAffineHom
  have hmax : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)
      ((𝔹).map u ≫ (((𝔹).obj H).innerIso t).hom) :=
    (maximalTorusBaseChangeForward F K H U u hu).comp_iso _
  have hinv := Descent.GaloisInvariantClosedSubgroup.overlap_range_eq hmax.2.1
    (galois_range_eq hu t heq hZ)
  obtain ⟨R, j, e, hj, -, he⟩ := hmax.exists_descent_of_overlap_range_eq hinv
  exact ⟨R, j, e, hj, he⟩

end Geometric

/-! ### The descended torus in the connected centralizer -/

section Factor

/-- Homomorphisms out of a connected reductive group over an algebraically closed field are
determined by their rational points. -/
theorem ext_points {K : Type} [Field K] [IsAlgClosed K]
    {G G' : GroupScheme (Spec (CommRingCat.of K))} (hG : IsConnectedReductive G)
    (hG' : IsConnectedReductive G')
    {f g : G ⟶ G'} (h : ∀ x, rationalPoints.map f x = rationalPoints.map g x) : f = g := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffineHom G'.X.hom := hG'.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have : IsReduced G.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _ G.X.hom
  exact Grp.hom_ext _ _ (hom_ext_rationalPoints h)

variable {F : Type} [Field F] [CharZero F]

local notation "K" => SeparableClosure F
local notation "A" => CommAlgCat.of F (SeparableClosure F)
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

/-- Homomorphisms out of a connected reductive group are determined by their
separable-closure points. -/
theorem ext_geometric {T H : GroupScheme (Spec (CommRingCat.of F))} (hT : IsConnectedReductive T)
    (hH : IsConnectedReductive H) {f g : T ⟶ H} (h : ∀ x, T.affinePointsTarget f A x = T.affinePointsTarget g A x) :
    f = g := by
  have : Surjective (baseMap F K) := (fieldExtension_fpqc F K).1
  have : Flat (baseMap F K) := (fieldExtension_fpqc F K).2.1
  have : QuasiCompact (baseMap F K) := (fieldExtension_fpqc F K).2.2
  have he : (GroupScheme.baseChange (baseMap F K)).map f =
      (GroupScheme.baseChange (baseMap F K)).map g := by
    apply ext_points (hT.baseChange_fieldPoint _) (hH.baseChange_fieldPoint _)
    intro x
    apply (baseChangeCoeffEquiv F K H).injective
    rw [baseChangeCoeffEquiv_map, baseChangeCoeffEquiv_map, h]
  apply Grp.hom_ext
  apply (Over.pullback (baseMap F K)).map_injective
  exact congrArg (fun a => a.hom.hom) he

omit [CharZero F] in
/-- Separable-closure points of a descended torus are the conjugated geometric torus. -/
theorem range_affinePointsTarget_eq {R T H : GroupScheme (Spec (CommRingCat.of F))}
    (j : R ⟶ H) (u : T ⟶ H) (t : rationalPoints ((𝔹).obj H)) (e : (𝔹).obj R ≅ (𝔹).obj T)
    (he : (𝔹).map j = e.hom ≫ (𝔹).map u ≫ (((𝔹).obj H).innerIso t).hom) :
    (R.affinePointsTarget j A).range =
      (T.affinePointsTarget u A).range.map
        (MulAut.conj (baseChangeCoeffEquiv F K H t)).toMonoidHom := by
  have key (y : rationalPoints ((𝔹).obj R)) :
      R.affinePointsTarget j A (baseChangeCoeffEquiv F K R y) =
        MulAut.conj (baseChangeCoeffEquiv F K H t)
          (T.affinePointsTarget u A (baseChangeCoeffEquiv F K T (rationalPoints.map e.hom y))) := by
    rw [← baseChangeCoeffEquiv_map, ← baseChangeCoeffEquiv_conj]
    congr 1
    change rationalPoints.map ((𝔹).map j) y = _
    rw [he, rationalPoints.map_apply, rationalPoints.map_apply, rationalPoints.map_apply,
      Grp.comp_hom_hom, Category.assoc]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := (baseChangeCoeffEquiv F K R).surjective y
    rw [key]
    exact ⟨_, ⟨_, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    refine ⟨baseChangeCoeffEquiv F K R
      (rationalPoints.map e.inv ((baseChangeCoeffEquiv F K T).symm z)), ?_⟩
    rw [key]
    have hz : rationalPoints.map e.hom (rationalPoints.map e.inv
        ((baseChangeCoeffEquiv F K T).symm z)) = (baseChangeCoeffEquiv F K T).symm z := by
      rw [rationalPoints.map_apply, rationalPoints.map_apply, Category.assoc,
        ← Grp.comp_hom_hom, e.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
    rw [hz, MulEquiv.apply_symm_apply]
    rfl

/-- A maximal torus whose points commute with the conjugating point `ε` lies in the
connected centralizer of `ε`, as a maximal torus. -/
theorem exists_factor {H E : GroupScheme (Spec (CommRingCat.of F))} {adj : Aut H} {k : E ⟶ H}
    (hk : IsConnectedFixed adj k) (redE : IsConnectedReductive E) (redH : IsConnectedReductive H)
    {ε : H.affinePoints A}
    (hadj : ∀ x, H.affinePointsTarget adj.asIso.hom A x = ε * x * ε⁻¹)
    {R : CommGroupScheme (Spec (CommRingCat.of F))} {j : R.toGrp ⟶ H} (hj : IsMaximalTorus j)
    (hε : ∀ x, Commute ε (affinePointsTarget R.toGrp j A x)) :
    ∃ j' : R.toGrp ⟶ E, IsMaximalTorus j' ∧ j' ≫ k = j := by
  have hR := hj.1.isConnectedReductive_of_fieldSplitting
  have hfix : j ≫ adj.asIso.hom = j := by
    apply ext_geometric hR redH
    intro x
    rw [DiagramGeometricClassProof.affinePointsTarget_comp, hadj, (hε x).eq,
      mul_inv_cancel_right]
  have : ConnectedSpace R.toGrp.X.left := hR.connectedSpace
  obtain ⟨j', hj'⟩ := FixedLeviCentralizerProof.exists_lift_of_isConnectedFixed hk j hfix
  have : Mono k.hom.hom := by
    obtain ⟨-, C, fC, jC, hrep, hjC, hji⟩ := id hk
    have : IsOpenImmersion jC.hom.hom.left := hjC
    have : Mono fC.hom.hom := hrep.1
    have : Mono jC.hom.hom := Over.mono_of_mono_left _
    rw [← hji, Grp.comp_hom_hom]
    infer_instance
  have : Smooth E.X.hom := redE.smooth
  have : ConnectedSpace E.X.left := redE.connectedSpace
  have : IsAffineHom E.X.hom := redE.isAffineHom
  have : Smooth H.X.hom := redH.smooth
  have : IsAffineHom H.X.hom := redH.isAffineHom
  have hkcl : IsClosedSubgroup k := HomImage.isClosedSubgroup_of_mono k
  refine ⟨j', ⟨hj.1, IsClosedSubgroup.of_comp hkcl (hj' ▸ hj.2.1), ?_⟩, hj'⟩
  intro T' i' f hT' hi' hf
  exact hj.2.2 T' (i' ≫ k) f hT' (hi'.comp hkcl) (by rw [← Category.assoc, hf, hj'])

end Factor

/-! ### The rational topologically unipotent point -/

section Unipotent

open _root_.Topology Filter LocalGalois LocalGalois.Separable

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

local notation "Ω" => SeparableClosure F
local notation "A" => CommAlgCat.of F (SeparableClosure F)

local instance compactGeometricTopology (G : GroupScheme (Spec (CommRingCat.of F))) :
    TopologicalSpace (G.affinePoints (CommAlgCat.of F (SeparableClosure F))) :=
  letI : TopologicalSpace A := sepClosureTopology F
  G.affinePointsTopologicalSpace A

local instance compactRationalTopology (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- The twisted rational map is natural in the group. -/
theorem twistRationalMap_map {G H : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ H)
    (x : rationalPoints G) :
    twistRationalMap F H (rationalPoints.map f x) =
      G.affinePointsTarget f A (twistRationalMap F G x) := by
  change GaloisPoint.extend F Ω H (rationalCoeffEquiv F H (rationalPoints.map f x)) = _
  rw [rationalCoeffEquiv_map]
  exact DFunLike.congr_fun
    (G.affinePointsTarget_naturality f (CommAlgCat.ofHom (Algebra.ofId F Ω))) _

/-- The twisted rational map is an embedding. -/
theorem isEmbedding_twistRationalMap {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] : IsEmbedding (twistRationalMap F G) := by
  let := localNormedField F
  let := localNormedField_ultrametric F
  let := localNormedField_complete F
  let := sepClosureNormedField F
  let := spectralNorm.normedAlgebra F Ω
  have h : IsInducing (algebraMap F Ω) := (algebraMap_isometry F Ω).isEmbedding.isInducing
  exact IsEmbedding.subtypeVal.comp (GaloisPoint.rationalFixedHomeomorph F Ω G h).isEmbedding

/-- A Galois-fixed topologically unipotent point in the image of a closed subgroup comes from a
topologically unipotent rational point of the subgroup. -/
theorem exists_rational_unipotent {R H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine R.X.left] [IsAffine H.X.left] {i : R ⟶ H} (hi : IsClosedSubgroup i)
    {u₀ : H.affinePoints A} (hu : u₀ ∈ (R.affinePointsTarget i A).range)
    (hr : ∀ σ : Ω ≃ₐ[F] Ω, σ • u₀ = u₀) (ht : IsTopUnipotent (residueChar F) u₀) :
    ∃ x : rationalPoints R, IsTopUnipotent (residueChar F) x ∧
      twistRationalMap F H (rationalPoints.map i x) = u₀ := by
  obtain ⟨y, rfl⟩ := hu
  have hinj := DiagramGeometricClassProof.affinePointsTarget_injective (K := Ω) i hi
  have hy (σ : Ω ≃ₐ[F] Ω) : σ • y = y :=
    hinj (by rw [DiagramCompactTorusProof.affinePointsTarget_smul, hr σ])
  let E := (rationalCoeffEquiv F R).trans (GaloisPoint.algebraicFixedEquiv F Ω R)
  let x := E.symm ⟨y, hy⟩
  have hx : twistRationalMap F R x = y := congrArg Subtype.val (E.apply_symm_apply ⟨y, hy⟩)
  have hmap (z : rationalPoints R) :
      twistRationalMap F H (rationalPoints.map i z) =
        R.affinePointsTarget i A (twistRationalMap F R z) := twistRationalMap_map i z
  refine ⟨x, ?_, by rw [hmap, hx]⟩
  have : IsClosedImmersion i.hom.hom.left := hi
  have hemb : IsEmbedding (fun z : rationalPoints R => twistRationalMap F H
      (rationalPoints.map i z)) :=
    isEmbedding_twistRationalMap.comp (isEmbedding_rationalPointMap F i.hom.hom)
  apply hemb.isInducing.tendsto_nhds_iff.mpr
  simpa only [Function.comp_def, map_one, map_pow, hmap, hx, IsTopUnipotent] using ht

end Unipotent

/-! ### The exponential bound -/

section Rank

/-- A homomorphism of split tori over a field of characteristic zero that is surjective on
rational points has target rank at most its source rank. -/
theorem splitTorus_card_le_of_surjective {k : Type} [Field k] [CharZero k] {I J : Type}
    [Finite I] [Finite J]
    (f : splitTorus (Spec (CommRingCat.of k)) I ⟶ splitTorus (Spec (CommRingCat.of k)) J)
    (hf : Function.Surjective (rationalPoints.map f)) : Nat.card J ≤ Nat.card I := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let _ : Fintype J := Fintype.ofFinite J
  have hinj : Function.Injective (splitTorus.characterRows f) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro n hn
    have hn' (i : I) : ∑ j, splitTorus.characterMatrix f j i * n j = 0 := by
      have h := congrFun hn i
      simp only [splitTorus.characterRows, Fintype.linearCombination_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    let c : (CommRingCat.of k)ˣ := Units.mk0 (2 : k) two_ne_zero
    obtain ⟨x, hx⟩ := hf ((splitTorus.affinePointsEquiv J (𝟙 (Spec (CommRingCat.of k)))).symm
      fun j => c ^ n j)
    let τ := splitTorus.affinePointsEquiv I (𝟙 (Spec (CommRingCat.of k))) x
    have hcoord (j : J) : c ^ n j = ∏ i, τ i ^ splitTorus.characterMatrix f j i := by
      rw [← splitTorus.affinePointsEquiv_comp]
      change _ = splitTorus.affinePointsEquiv J (𝟙 _) (rationalPoints.map f x) j
      rw [hx, MulEquiv.apply_symm_apply]
    have hprod : c ^ (∑ j, n j * n j) = 1 := by
      calc c ^ (∑ j, n j * n j) = ∏ j, (c ^ n j) ^ n j := by
            rw [← GroupScheme.SpecialLinear.FinSucc.prod_zpow_eq_zpow_sum]
            exact Finset.prod_congr rfl fun j _ => (zpow_mul _ _ _)
        _ = ∏ j, ∏ i, τ i ^ (splitTorus.characterMatrix f j i * n j) := by
            refine Finset.prod_congr rfl fun j _ => ?_
            rw [hcoord, ← Finset.prod_zpow]
            exact Finset.prod_congr rfl fun i _ => (zpow_mul _ _ _).symm
        _ = ∏ i, τ i ^ (∑ j, splitTorus.characterMatrix f j i * n j) := by
            rw [Finset.prod_comm]
            exact Finset.prod_congr rfl fun i _ => GroupScheme.SpecialLinear.FinSucc.prod_zpow_eq_zpow_sum _ _ _
        _ = 1 := by simp only [hn', zpow_zero, Finset.prod_const_one]
    have hN : 0 ≤ ∑ j, n j * n j := Finset.sum_nonneg fun j _ => mul_self_nonneg _
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hN
    rw [hm, zpow_natCast] at hprod
    have h2 : ((2 ^ m : ℕ) : k) = ((1 : ℕ) : k) := by
      have := congrArg Units.val hprod
      simpa [c] using this
    have hm0 : m = 0 := by
      have := Nat.cast_injective h2
      rcases Nat.pow_eq_one.mp this with h | h
      · exact absurd h (by norm_num)
      · exact h
    rw [hm0, Nat.cast_zero] at hm
    funext j
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (n j)).mp hm j
      (Finset.mem_univ _)
    exact mul_self_eq_zero.mp this
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact h

/-- The Lie dimension of a group that splits as a torus over an extension field is the rank. -/
theorem finrank_lieKernel_eq_card {F L : Type} [Field F] [Field L] [Algebra F L]
    {X : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom X.X.hom]
    [LocallyOfFiniteType X.X.hom] {J : Type} [Finite J]
    (e : (GroupScheme.baseChange (algebraBaseMap F L)).obj X ≅
      splitTorus (Spec (CommRingCat.of L)) J) :
    Module.finrank F (Additive (lieKernel X F)) = Nat.card J := by
  have : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F L)).obj X).X.hom := by
    change IsAffineHom (Limits.pullback.snd X.X.hom (algebraBaseMap F L))
    infer_instance
  have : IsAffineHom (splitTorus (Spec (CommRingCat.of L)) J).X.hom := isAffineHom_splitTorus _ J
  have h := (Lie.targetEquiv e L).finrank_eq
  rw [← Langlands.GroupScheme.TorusExistence.finrank_lieKernel_baseChange X L, h,
    splitTorus.finrank_lieKernel]

variable {F : Type} [Field F] [CharZero F]

local notation "K" => SeparableClosure F
local notation "A" => CommAlgCat.of F (SeparableClosure F)

/-- A homomorphism of tori over the separable closure that is surjective on points does not
increase the split rank. -/
theorem card_le_of_surjective {T U : GroupScheme (Spec (CommRingCat.of F))}
    (ξ : baseChanged F K T ⟶ baseChanged F K U)
    (hξ : Function.Surjective (diagramExtensionPoints ξ)) {I J : Type} [Finite I] [Finite J]
    (eT : baseChanged F K T ≅ splitTorus (Spec (CommRingCat.of K)) I)
    (eU : baseChanged F K U ≅ splitTorus (Spec (CommRingCat.of K)) J) :
    Nat.card J ≤ Nat.card I := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  apply splitTorus_card_le_of_surjective (eT.inv ≫ ξ ≫ eU.hom)
  intro y
  obtain ⟨x, hx⟩ := hξ (baseChangeCoeffEquiv F K U (rationalPoints.map eU.inv y))
  have hz : rationalPoints.map ξ ((baseChangeCoeffEquiv F K T).symm x) =
      rationalPoints.map eU.inv y :=
    (baseChangeCoeffEquiv F K U).injective hx
  refine ⟨rationalPoints.map eT.hom ((baseChangeCoeffEquiv F K T).symm x), ?_⟩
  have hTi : eT.hom.hom.hom ≫ eT.inv.hom.hom = 𝟙 _ := by
    rw [← Grp.comp_hom_hom, eT.hom_inv_id]
    rfl
  have hUi : eU.inv.hom.hom ≫ eU.hom.hom.hom = 𝟙 _ := by
    rw [← Grp.comp_hom_hom, eU.inv_hom_id]
    rfl
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] at hz ⊢
  rw [reassoc_of% hTi, reassoc_of% hz, hUi, Category.comp_id]

end Rank

section Bound

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The exponential bound is monotone in the rank and the dimension. -/
theorem waldspurgerBound_mono {r r' d d' : ℕ} (h : WaldspurgerBound F r d)
    (hr : r' ≤ r) (hd : d' ≤ d) : WaldspurgerBound F r' d' := by
  obtain ⟨e, he, hv, hde, hm⟩ := h
  exact ⟨e, he, hv, lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right e hd) 1) hde,
    fun m hm0 hmt => hm m hm0 (hmt.trans hr)⟩

variable [CharZero F]

local notation "Ω" => SeparableClosure F
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

/-- A torus `R` inherits the exponential bound of `G` when, over the separable closure, it
becomes isomorphic to a torus `U` that receives a homomorphism, surjective on points, from a
maximal torus `T` of `G`. -/
theorem waldspurgerGroupBound_of_quotient {G : GroupScheme (Spec (CommRingCat.of F))}
    (redG : IsConnectedReductive G) {T U R : CommGroupScheme (Spec (CommRingCat.of F))}
    {t : T.toGrp ⟶ G} (ht : IsMaximalTorus t) (hU : IsTorus U.toGrp) (hR : IsTorus R.toGrp)
    (ξ : baseChanged F Ω T.toGrp ⟶ baseChanged F Ω U.toGrp)
    (hξ : Function.Surjective (diagramExtensionPoints ξ))
    (e : (𝔹).obj R.toGrp ≅ (𝔹).obj U.toGrp)
    (hG : letI : IsAffineHom G.X.hom := redG.isAffineHom
      WaldspurgerGroupBound F G) :
    letI : IsAffineHom R.toGrp.X.hom := hR.isConnectedReductive_of_fieldSplitting.isAffineHom
    WaldspurgerGroupBound F R.toGrp := by
  let : IsAffineHom G.X.hom := redG.isAffineHom
  have redT := ht.1.isConnectedReductive_of_fieldSplitting
  have redU := hU.isConnectedReductive_of_fieldSplitting
  have redR := hR.isConnectedReductive_of_fieldSplitting
  let : IsAffineHom R.toGrp.X.hom := redR.isAffineHom
  let : IsAffineHom T.toGrp.X.hom := redT.isAffineHom
  let : IsAffineHom U.toGrp.X.hom := redU.isAffineHom
  have : Smooth G.X.hom := redG.smooth
  have : Smooth T.toGrp.X.hom := redT.smooth
  have : Smooth U.toGrp.X.hom := redU.smooth
  have : Smooth R.toGrp.X.hom := redR.smooth
  have hTb : WaldspurgerGroupBound F T.toGrp := hG.of_closedSubgroup ht.2.1
  obtain ⟨IT, _, ⟨eT⟩⟩ := isSplitTorus_baseChange_separableClosure ht.1
  obtain ⟨IU, _, ⟨eU⟩⟩ := isSplitTorus_baseChange_separableClosure hU
  obtain ⟨JT, _, ⟨eT'⟩⟩ : IsSplitTorus
      ((GroupScheme.baseChange (toAlgebraicClosure F)).obj T.toGrp) :=
    (ht.1.baseChange (K := AlgebraicClosure F)).isRelativeTorus.isSplitTorus_of_isAlgClosed
  obtain ⟨IR, _, ⟨eR⟩⟩ : IsSplitTorus
      ((GroupScheme.baseChange (toAlgebraicClosure F)).obj R.toGrp) :=
    (hR.baseChange (K := AlgebraicClosure F)).isRelativeTorus.isSplitTorus_of_isAlgClosed
  have hRU : Module.finrank F (Additive (lieKernel R.toGrp F)) = Nat.card IU :=
    finrank_lieKernel_eq_card (e ≪≫ eU)
  have hRR : Module.finrank F (Additive (lieKernel R.toGrp F)) = Nat.card IR :=
    finrank_lieKernel_eq_card (L := AlgebraicClosure F) eR
  have hTT : Module.finrank F (Additive (lieKernel T.toGrp F)) = Nat.card IT :=
    finrank_lieKernel_eq_card eT
  have hTT' : Module.finrank F (Additive (lieKernel T.toGrp F)) = Nat.card JT :=
    finrank_lieKernel_eq_card (L := AlgebraicClosure F) eT'
  have hUT : Nat.card IU ≤ Nat.card IT := card_le_of_surjective ξ hξ eT eU
  intro I _ i hi
  have hI : Nat.card I ≤ Nat.card IR := by
    have : IsClosedImmersion i.hom.hom.left := hi
    have : Mono i.hom.hom := Over.mono_of_mono_left _
    have : Mono (i ≫ eR.hom).hom.hom := by rw [Grp.comp_hom_hom]; infer_instance
    exact splitTorus.card_le_of_mono (i ≫ eR.hom) this
  have hb := hTb JT eT'.inv (IsClosedSubgroup.of_iso eT'.symm)
  exact waldspurgerBound_mono hb (by omega) (by omega)

end Bound

end DiagramCompactTorusProof

universe v

open DiagramCompactTorusProof in
/-- **The rational torus of the compact endoscopic element.** The centralizer of `gamma` is a
conjugate of the reference torus over the separable closure; it descends to a rational maximal
torus, which lies in the connected centralizer of `ε` and carries the rational point of `u₀`. -/
theorem diagramCompactTorusStatement : DiagramCompactTorusStatement.{v} := by
  intro F _ _ _ _ _ D hG A Z X B O ε Q gamma u₀ htor hrat hcomm hdec hue hfix htop
  obtain ⟨h, t, hgt⟩ := htor
  have hZ : ∀ σ : SeparableClosure F ≃ₐ[F] SeparableClosure F,
      ∃ c ∈ Subgroup.center (D.H.affinePoints A), σ • gamma = c * gamma :=
    fun σ => ⟨_, Z.centerH σ, hrat σ⟩
  have heq := centralizer_eq D.redH D.maxU hgt hcomm
  let s := (baseChangeCoeffEquiv F (SeparableClosure F) D.H).symm h
  have hs : baseChangeCoeffEquiv F (SeparableClosure F) D.H s = h :=
    MulEquiv.apply_symm_apply _ _
  obtain ⟨R, j, e, hj, he⟩ := exists_descent D.redH D.maxU s (by rw [hs]; exact heq) hZ
  have hcent : Subgroup.centralizer ({gamma} : Set (D.H.affinePoints A)) =
      (affinePointsTarget R.toGrp j A).range := by
    rw [range_affinePointsTarget_eq j D.u s e he, hs, heq]
  have hεmem : ε ∈ Subgroup.centralizer ({gamma} : Set (D.H.affinePoints A)) := by
    rw [Subgroup.mem_centralizer_singleton_iff, hdec, ← mul_assoc, ← hue.eq]
  have hε : ∀ x, Commute ε (affinePointsTarget R.toGrp j A x) := by
    intro x
    have hx : affinePointsTarget R.toGrp j A x ∈
        Subgroup.centralizer ({gamma} : Set (D.H.affinePoints A)) := by
      rw [hcent]
      exact ⟨x, rfl⟩
    exact congrArg Subtype.val (hcomm.is_comm.comm ⟨ε, hεmem⟩ ⟨_, hx⟩)
  obtain ⟨j', hj', hjk⟩ := exists_factor Q.pair.neutral Q.pair.redE D.redH Q.pair.acts hj hε
  have redR := hj.1.isConnectedReductive_of_fieldSplitting
  have : IsAffineHom R.toGrp.X.hom := redR.isAffineHom
  have : IsAffine R.toGrp.X.left := isAffine_of_isAffineHom R.toGrp.X.hom
  have : IsAffineHom D.H.X.hom := D.redH.isAffineHom
  have : IsAffine D.H.X.left := isAffine_of_isAffineHom D.H.X.hom
  have hu₀ : u₀ ∈ (affinePointsTarget R.toGrp (j' ≫ Q.pair.k) A).range := by
    rw [hjk, ← hcent, Subgroup.mem_centralizer_singleton_iff, hdec, mul_assoc u₀ ε u₀,
      ← hue.eq]
  have hcl : IsClosedSubgroup (j' ≫ Q.pair.k) := by
    rw [hjk]
    exact hj.2.1
  obtain ⟨x, hxtop, hxu⟩ := exists_rational_unipotent hcl hu₀ hfix htop
  exact ⟨{ R := R, j := j', maximal := hj'
           ambient := by rw [hjk]; exact hj
           centralizer := by rw [hjk]; exact hcent
           epsilon := by rw [hjk, ← hcent]; exact hεmem
           u := x
           unipotent := hxu
           top := hxtop
           bound := waldspurgerGroupBound_of_quotient D.redG D.maxT D.maxU.1 hj'.1 D.ξ
             D.quotient.1 e hG }⟩

end Langlands.Endoscopy.Weighted
