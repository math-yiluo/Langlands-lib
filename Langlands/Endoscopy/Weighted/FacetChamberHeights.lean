import Langlands.Endoscopy.Weighted.FacetChamberDictionary
import Langlands.Endoscopy.Weighted.LocalVerticesProof
import Langlands.Endoscopy.Weighted.FacetProjection

/-! # Heights of nested rational parabolics in the fixed apartment -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GMFamily
open scoped CategoryTheory.MonObj ValuativeRel RealInnerProductSpace

universe i x y r u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 140000

namespace LocalParabolic

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G M L : GroupScheme (Spec (CommRingCat.of F))}
  {B : IntegralModel ↥𝒪[F] F G} {i : M ⟶ G} {l : L ⟶ G} {j : M ⟶ L}

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A rational parabolic contained in another one factors through it, compatibly with the
inclusions of the Levis. -/
theorem exists_hom_of_range_le (P : LocalParabolic B i) (Q : LocalParabolic B l)
    (hj : j ≫ l = i) (h : SubgroupFunctor.range P.p ≤ SubgroupFunctor.range Q.p) :
    ∃ φ : P.P ⟶ Q.P, φ ≫ Q.p = P.p ∧ P.l ≫ φ = j ≫ Q.l := by
  have : IsClosedImmersion P.p.hom.hom.left := P.parabolic.isClosedSubgroup
  have : IsClosedImmersion Q.p.hom.hom.left := Q.parabolic.isClosedSubgroup
  have : Mono P.p.hom.hom := Over.mono_of_mono_left _
  have : Mono Q.p.hom.hom := Over.mono_of_mono_left _
  obtain ⟨φ, hφ⟩ := SubgroupFunctor.exists_factor_of_range_le h
  refine ⟨φ, hφ, ?_⟩
  have hQ : (SubgroupFunctor.range Q.p).IsRepresentedBy Q.p := ⟨inferInstance, rfl⟩
  apply hQ.hom_ext
  rw [Category.assoc, hφ, P.inclusion, Category.assoc, Q.inclusion, hj]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- On the smaller parabolic, the characters of the larger Levi pulled back along the larger
retraction agree with their restrictions to the smaller Levi pulled back along its
retraction. -/
theorem retract_comp_character_of_le (P : LocalParabolic B i) (Q : LocalParabolic B l)
    (φ : P.P ⟶ Q.P) (hφ : P.l ≫ φ = j ≫ Q.l) (χ : rationalCharacters L) :
    (P.retract ≫ j) ≫ χ.toMul = (φ ≫ Q.retract) ≫ χ.toMul := by
  obtain ⟨U, r, _, hr, hmul, _, _⟩ := P.levi.exists_unipotentRadical_retraction
  apply hom_eq_to_splitTorus_of_levi P.l r hr.1.isUnipotent hmul isSplitTorus_gm
  simp only [← Category.assoc, P.retract_spec, Category.id_comp, hφ]
  rw [Category.assoc j Q.l Q.retract, Q.retract_spec, Category.comp_id]

private theorem valuationHeight_map_apply {H H' : GroupScheme (Spec (CommRingCat.of F))}
    (f : H ⟶ H') (z : rationalPoints H) (χ : rationalCharacters H') :
    valuationHeight H' (rationalPoints.map f z) χ =
      valuationHeight H z (characterRestrict f χ) := by
  simp only [valuationHeight, AddMonoidHom.neg_apply, AddMonoidHom.comp_apply,
    Plancherel.rationalCharacterValuation_characterRestrict]

variable [IsAffineHom G.X.hom]

/-- **Heights of nested parabolics.** If the parabolic `P` with Levi `M` lies in the parabolic
`Q` with Levi `L ⊇ M`, the height of `Q` on a character of `L` is the height of `P` on its
restriction to `M`. -/
theorem height_apply_of_range_le (P : LocalParabolic B i) (Q : LocalParabolic B l)
    (hj : j ≫ l = i) (h : SubgroupFunctor.range P.p ≤ SubgroupFunctor.range Q.p)
    (g : rationalPoints G) (χ : rationalCharacters L) :
    Q.height g χ = P.height g (characterRestrict j χ) := by
  obtain ⟨φ, hφp, hφl⟩ := P.exists_hom_of_range_le Q hj h
  obtain ⟨_, ⟨b, rfl⟩, k, hk, hg⟩ := Set.eq_univ_iff_forall.mp P.covering g
  have hb : (rationalPoints.map P.p b)⁻¹ * g ∈ B.integralPoints := by
    rw [← hg, inv_mul_cancel_left]
    exact hk
  have hpb : rationalPoints.map Q.p (rationalPoints.map φ b) = rationalPoints.map P.p b := by
    conv => rhs; rw [← hφp]
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  have hrb : rationalPoints.map Q.retract (rationalPoints.map φ b) =
      rationalPoints.map (φ ≫ Q.retract) b := by
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  have hrb' : rationalPoints.map j (rationalPoints.map P.retract b) =
      rationalPoints.map (P.retract ≫ j) b := by
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  rw [P.height_eq g b hb, Q.height_eq g (rationalPoints.map φ b) (by rwa [hpb]), hrb,
    ← valuationHeight_map_apply j, hrb', valuationHeight_map_apply, valuationHeight_map_apply]
  congr 1
  exact congrArg Additive.ofMul (P.retract_comp_character_of_le Q φ hφl χ).symm

end LocalParabolic

namespace Facet

variable {D : BasedDatum.{i,x,y}} {R T : Set D.I} {k : Type r} [Field k]

namespace Transport

/-- The restriction of a transport to a subset of its roots stable under all its index
permutations. -/
def restrictTo (t : Transport R k) (h : T ⊆ R)
    (hT : ∀ τ (a : R), a.val ∈ T → (t.index τ a).val ∈ T) : Transport T k where
  weight := t.weight
  index τ := by
    let u : T → T := fun a => ⟨(t.index τ (Set.inclusion h a)).val,
      hT τ (Set.inclusion h a) a.property⟩
    have hu : Function.Injective u := by
      intro a b hab
      apply Set.inclusion_injective h
      apply (t.index τ).injective
      exact Subtype.ext (congrArg (fun i : T => i.val) hab)
    exact Equiv.ofBijective u ⟨hu, Finite.surjective_of_injective hu⟩
  root τ a := t.root τ (Set.inclusion h a)
  shift τ a := t.shift τ (Set.inclusion h a)
  residue τ a := t.residue τ (Set.inclusion h a)

theorem restricts_restrictTo (t : Transport R k) (h : T ⊆ R)
    (hT : ∀ τ (a : R), a.val ∈ T → (t.index τ a).val ∈ T) :
    t.Restricts (t.restrictTo h hT) h :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end Transport

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

namespace Chart

variable {C : Chart R P} {L : Chart T P} {h : T ⊆ R} {l : L.G ⟶ C.G}
  {Bm : IntegralModel ↥𝒪[F] F C.G}

/-- The pairing of a rational parabolic is invariant under the transport realized by `C`. -/
theorem Restricts.pairing_weight {t : Transport R k} (ht : C.Realizes t)
    (hl : C.Restricts L h l) (Q : LocalParabolic Bm l) (τ : TameOperator k) (χ : D.X) :
    hl.pairing Q (t.weight τ χ) = hl.pairing Q χ := by
  obtain ⟨ψ, hψ, -⟩ := hl.exists_cocharacter Q
  exact hψ.weight_transport ht τ χ

/-- The Levi roots of a rational parabolic are stable under the index permutations of the
transport. -/
theorem Restricts.index_mem {t : Transport R k} (ht : C.Realizes t)
    (hl : C.Restricts L h l) (Q : LocalParabolic Bm l) (τ : TameOperator k) (a : R)
    (ha : a.val ∈ T) : (t.index τ a).val ∈ T := by
  rw [← hl.pairing_root_eq_zero_iff Q (t.index τ a).property, ← t.root τ a,
    hl.pairing_weight ht Q τ, hl.pairing_root_eq_zero_iff Q a.property]
  exact ha

end Chart

variable {S q : Set D.I} {t : Transport R k} {v₀ : ToralPoint D ℚ} {I : Set D.I} {W : Words I}
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {Y : Inherited t S W v₀ e P}

namespace Inherited.Parabolic

variable (J : Y.Parabolic T q)

/-- The transport restricted to the Levi roots of `J`. -/
def transport : Transport T k :=
  t.restrictTo J.sub fun τ a ha => J.restricts.index_mem Y.realizes J.Q τ a ha

omit [FiniteDimensional ℝ V] in
theorem restricts_transport : t.Restricts J.transport J.sub :=
  t.restricts_restrictTo J.sub _

/-- **Heights of the chambers of a face.** The height vector of `J.Q` is the orthogonal
projection to the flat of `T` of the height vector of every rational parabolic with Levi `M`
contained in `J.Q`. -/
theorem heightVector_eq_projection (he : t.Invariant e) (b : J.Chambers)
    (g : rationalPoints Y.C.G) :
    J.heightVector g = (t.flat e T).orthogonalProjectionOnto
      ((LinearEquiv.ofBijective (Y.M.eval t e) Y.height).symm
        ((Y.parabolics.chart b.val).height g) : V) := by
  set hb := (LinearEquiv.ofBijective (Y.M.eval t e) Y.height).symm
    ((Y.parabolics.chart b.val).height g) with hb_def
  apply J.height.1
  apply AddMonoidHom.ext
  intro χ
  rw [J.eval_heightVector, Chart.eval_projection J.L he J.restricts_transport hb χ,
    LocalParabolic.height_apply_of_range_le (Y.parabolics.chart b.val) J.Q J.inclusion
      b.property g χ, ← J.retains.character χ]
  have hy := (LinearEquiv.ofBijective (Y.M.eval t e) Y.height).apply_symm_apply
    ((Y.parabolics.chart b.val).height g)
  rw [← hb_def] at hy
  exact (DFunLike.congr_fun hy (characterRestrict J.j χ)).symm

/-- The `height` field of the face data: the height vector of `J.Q` differs from that of every
chamber of `J` by a vector orthogonal to the flat of `T`. -/
theorem heightVector_sub_mem (he : t.Invariant e) (b : J.Chambers)
    (g : rationalPoints Y.C.G) :
    ((J.heightVector g : V) - ((LinearEquiv.ofBijective (Y.M.eval t e) Y.height).symm
      ((Y.parabolics.chart b.val).height g) : V)) ∈ (t.flat e T)ᗮ := by
  rw [J.heightVector_eq_projection he b g, ← neg_sub]
  exact Submodule.neg_mem _ (Submodule.sub_starProjection_mem_orthogonal _)

/-- **Face data of every rational parabolic.** For a chamber dictionary `c` that sends each
rational parabolic with Levi `M` to its chamber `Y.chamberMap b`, every rational parabolic `J`
has the face data `J.FaceData c`. -/
theorem faceData
    (c : Fin (Y.parabolics.n + 1) ≃ GMFamily.parabolics (t.rootVectors e R) (t.inside e S))
    (hc : ∀ b, c b = Y.chamberMap b) (he : t.Invariant e) : J.FaceData c where
  face := J.rootVectors_mem_faces
  levi := J.leviRoots_rootVectors
  chamber b := by
    rw [hc b]
    exact J.range_le_iff b
  height b g := J.heightVector_sub_mem he b g

end Inherited.Parabolic

end Facet

end Langlands.Endoscopy.Weighted
