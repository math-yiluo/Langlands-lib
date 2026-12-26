import Langlands.Endoscopy.Weighted.DiagramUnramifiedCoordinates
import Langlands.Endoscopy.Weighted.DiagramGeometricQuotientProof
import Langlands.Endoscopy.Weighted.DiagramFixedIsogenyProof
import Langlands.Endoscopy.Weighted.DiagramTorusProof
import Langlands.Endoscopy.Weighted.FixedLeviCentralizerProof
import Langlands.Endoscopy.Weighted.IntegralFixedCosetCompletedProof
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof

/-! # Cocharacter maps of the unramified diagram: proof -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField Nonstandard

universe u v

namespace DiagramUnramifiedCoordinatesProof

section Push

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T U V : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F K)

theorem groupHom_push (q : (𝔹).obj T.toGrp ⟶ (𝔹).obj U.toGrp)
    (x : cocharacterLattice ((𝕋).obj T)) :
    CommGroupScheme.groupHom (diagramPush q x) = CommGroupScheme.groupHom x ≫ q := rfl

theorem push_comp (q : (𝔹).obj T.toGrp ⟶ (𝔹).obj U.toGrp)
    (q' : (𝔹).obj U.toGrp ⟶ (𝔹).obj V.toGrp) (x : cocharacterLattice ((𝕋).obj T)) :
    diagramPush (q ≫ q') x = diagramPush q' (diagramPush q x) := by
  apply Additive.toMul.injective
  change CommGroupScheme.groupHom x ≫ (q ≫ q') =
    (CommGroupScheme.groupHom x ≫ q) ≫ q'
  exact (Category.assoc _ _ _).symm

theorem push_id (x : cocharacterLattice ((𝕋).obj T)) :
    diagramPush (𝟙 ((𝔹).obj T.toGrp)) x = x := by
  apply Additive.toMul.injective
  change CommGroupScheme.groupHom x ≫ 𝟙 _ = CommGroupScheme.groupHom x
  exact Category.comp_id _

theorem push_injective (q : (𝔹).obj T.toGrp ⟶ (𝔹).obj U.toGrp) [Mono q.hom.hom] :
    Function.Injective (diagramPush q) := by
  intro x y h
  apply Additive.toMul.injective
  exact FixedLeviCentralizerProof.cancel_mono_hom q (congrArg CommGroupScheme.groupHom h)

theorem push_bijective_of_inverse (f : (𝔹).obj T.toGrp ⟶ (𝔹).obj U.toGrp)
    (g : (𝔹).obj U.toGrp ⟶ (𝔹).obj T.toGrp) (hfg : f ≫ g = 𝟙 _) (hgf : g ≫ f = 𝟙 _) :
    Function.Bijective (diagramPush f) := by
  refine Function.bijective_iff_has_inverse.2 ⟨diagramPush g, fun x => ?_, fun x => ?_⟩
  · rw [← push_comp, hfg, push_id]
  · rw [← push_comp, hgf, push_id]

theorem push_bijective (c : (𝕋).obj T ≅ (𝕋).obj U) :
    Function.Bijective (diagramPush (T := T) (U := U) (CommGroupScheme.groupHom c.hom)) :=
  push_bijective_of_inverse (CommGroupScheme.groupHom c.hom) (CommGroupScheme.groupHom c.inv)
    (congrArg Additive.toMul c.hom_inv_id) (congrArg Additive.toMul c.inv_hom_id)

theorem push_nsmul (n : ℕ) (y : cocharacterLattice ((𝕋).obj T)) :
    diagramPush ((𝔹).map (CommGroupScheme.groupHom (n • 𝟙 T))) y = n • y := by
  have h := TorusSurjectionIsogenySection.baseChange_map_zsmul_id (algebraBaseMap F K) T (n : ℤ)
  rw [natCast_zsmul, natCast_zsmul] at h
  change y ≫ (𝕋).map (n • 𝟙 T) = n • y
  rw [h, Preadditive.comp_nsmul, Category.comp_id]

theorem push_comp_injective (f : (𝔹).obj T.toGrp ⟶ (𝔹).obj U.toGrp)
    (g : (𝔹).obj U.toGrp ⟶ (𝔹).obj V.toGrp) (hf : Function.Injective (diagramPush f))
    (hg : Function.Injective (diagramPush g)) : Function.Injective (diagramPush (f ≫ g)) := by
  intro a b h
  rw [push_comp, push_comp] at h
  exact hf (hg h)

end Push

section Generic

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {S T U W P : CommGroupScheme (Spec (CommRingCat.of F))}
  {Y Y' : Type*} [AddCommGroup Y] [Module ℤ Y] [AddCommGroup Y'] [Module ℤ Y']

local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F K)

/-- The image of the fixed lattice in coordinates is the fixed part of the twist. -/
theorem fixed_image (e : Y ≃ₗ[ℤ] cocharacterLattice ((𝕋).obj T)) (τ : Y → Y)
    (wK : (𝔹).obj W.toGrp ⟶ (𝔹).obj S.toGrp) (cK : (𝔹).obj S.toGrp ⟶ (𝔹).obj T.toGrp)
    (cK' : (𝔹).obj T.toGrp ⟶ (𝔹).obj S.toGrp) (hc : cK ≫ cK' = 𝟙 _) (hc' : cK' ≫ cK = 𝟙 _)
    (βK : (𝔹).obj S.toGrp ⟶ (𝔹).obj S.toGrp) (αK : (𝔹).obj T.toGrp ⟶ (𝔹).obj T.toGrp)
    (hI : βK ≫ cK = cK ≫ αK) (hw : wK ≫ βK = wK)
    (hlift : ∀ g : cocharacterLattice ((𝕋).obj S), diagramPush βK g = g →
      ∃ y, diagramPush wK y = g)
    (hτ : ∀ x, e (τ x) = diagramPush αK (e x)) (x : Y) :
    x ∈ LinearMap.range (e.symm.toLinearMap.comp (diagramPush (wK ≫ cK))) ↔ τ x = x := by
  rw [LinearMap.mem_range, ← e.injective.eq_iff, hτ]
  have e1 : ∀ y, (e.symm.toLinearMap.comp (diagramPush (wK ≫ cK))) y = x ↔
      diagramPush cK (diagramPush wK y) = e x := by
    intro y
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq, push_comp]
  simp only [e1]
  generalize e x = z
  constructor
  · rintro ⟨y, rfl⟩
    rw [← push_comp cK αK, ← push_comp wK (cK ≫ αK), ← push_comp wK cK, ← hI,
      ← Category.assoc, hw]
  · intro hz
    have hcb : cK' ≫ βK = αK ≫ cK' := by
      calc cK' ≫ βK = cK' ≫ βK ≫ cK ≫ cK' := by rw [hc, Category.comp_id]
        _ = cK' ≫ cK ≫ αK ≫ cK' := by rw [reassoc_of% hI]
        _ = αK ≫ cK' := by rw [reassoc_of% hc']
    obtain ⟨y, hy⟩ := hlift (diagramPush cK' z) (by
      rw [← push_comp, hcb, push_comp, hz])
    refine ⟨y, ?_⟩
    rw [hy, ← push_comp, hc', push_id]

/-- The square relating the fixed inclusion, the projection and the
endoscopic conjugation. -/
theorem square_aux (wK : (𝔹).obj W.toGrp ⟶ (𝔹).obj S.toGrp)
    (πK : (𝔹).obj S.toGrp ⟶ (𝔹).obj P.toGrp) (wπ : (𝔹).obj W.toGrp ⟶ (𝔹).obj P.toGrp)
    (cK : (𝔹).obj S.toGrp ⟶ (𝔹).obj T.toGrp) (ξ : (𝔹).obj T.toGrp ⟶ (𝔹).obj U.toGrp)
    (dK : (𝔹).obj P.toGrp ⟶ (𝔹).obj U.toGrp) (dK' : (𝔹).obj U.toGrp ⟶ (𝔹).obj P.toGrp)
    (hwπ : wπ = wK ≫ πK) (hπ : πK = cK ≫ ξ ≫ dK') (hd : dK' ≫ dK = 𝟙 _)
    (x : cocharacterLattice ((𝕋).obj W)) :
    diagramPush ξ (diagramPush (wK ≫ cK) x) = diagramPush dK (diagramPush wπ x) := by
  rw [← push_comp, ← push_comp, hwπ, hπ]
  simp only [Category.assoc, hd, Category.comp_id]

theorem twist_pow (e : Y ≃ₗ[ℤ] cocharacterLattice ((𝕋).obj T)) (τ : Y ≃ₗ[ℤ] Y)
    (α : Aut T.toGrp) (hτ : ∀ x, e (τ x) = diagramPush ((𝔹).map α.asIso.hom) (e x))
    (m : ℕ) (x : Y) :
    e ((τ ^ m) x) = diagramPush ((𝔹).map (α ^ m).asIso.hom) (e x) := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero τ, pow_zero α]
    change e x = _
    rw [Aut.one_asIso, Iso.refl_hom, CategoryTheory.Functor.map_id, push_id]
  | succ m ih =>
    rw [pow_succ τ m]
    change e ((τ ^ m) (τ x)) = _
    rw [ih, hτ, pow_succ, Aut.mul_asIso, Iso.trans_hom, CategoryTheory.Functor.map_comp,
      push_comp]

theorem twist_pow_eq_one (e : Y ≃ₗ[ℤ] cocharacterLattice ((𝕋).obj T)) (τ : Y ≃ₗ[ℤ] Y)
    (α : Aut T.toGrp) (hτ : ∀ x, e (τ x) = diagramPush ((𝔹).map α.asIso.hom) (e x))
    {n : ℕ} (hα : α ^ n = 1) : τ ^ n = 1 := by
  ext x
  apply e.injective
  change e ((τ ^ n) x) = e x
  rw [twist_pow e τ α hτ n x, hα, Aut.one_asIso, Iso.refl_hom, CategoryTheory.Functor.map_id,
    push_id]

theorem quotient_of (e : Y ≃ₗ[ℤ] cocharacterLattice ((𝕋).obj T))
    (e' : Y' ≃ₗ[ℤ] cocharacterLattice ((𝕋).obj U)) (τ : Y ≃ₗ[ℤ] Y)
    (αK : (𝔹).obj T.toGrp ⟶ (𝔹).obj T.toGrp) (hτ : ∀ x, e (τ x) = diagramPush αK (e x))
    (ξ : (𝔹).obj T.toGrp ⟶ (𝔹).obj U.toGrp) (hs : Function.Surjective (diagramPush ξ))
    (hk : ∀ x, diagramPush ξ x = 0 ↔ ∃ m : ℕ, 0 < m ∧ ∃ y, m • x = y - diagramPush αK y) :
    Function.Surjective (e'.symm.toLinearMap.comp ((diagramPush ξ).comp e.toLinearMap)) ∧
      ∀ x, e'.symm.toLinearMap.comp ((diagramPush ξ).comp e.toLinearMap) x = 0 ↔
        ∃ m : ℕ, 0 < m ∧ ∃ y, m • x = y - τ y := by
  refine ⟨fun y' => ?_, fun x => ?_⟩
  · obtain ⟨z, hz⟩ := hs (e' y')
    refine ⟨e.symm z, ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hz,
      LinearEquiv.symm_apply_apply]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [LinearEquiv.map_eq_zero_iff, hk]
    refine exists_congr fun m => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨e.symm y, e.injective ?_⟩
      rw [map_nsmul, hy, map_sub, hτ, LinearEquiv.apply_symm_apply]
    · rintro ⟨y, hy⟩
      refine ⟨e y, ?_⟩
      rw [← hτ, ← map_sub, ← hy, map_nsmul]

theorem push_square_nsmul (n : ℕ) (rK : (𝔹).obj P.toGrp ⟶ (𝔹).obj W.toGrp)
    (wπ : (𝔹).obj W.toGrp ⟶ (𝔹).obj P.toGrp)
    (h : rK ≫ wπ = (𝔹).map (CommGroupScheme.groupHom (n • 𝟙 P)))
    (y : cocharacterLattice ((𝕋).obj P)) :
    diagramPush wπ (diagramPush rK y) = n • y := by
  rw [← push_comp, h, push_nsmul]

end Generic


section Period

theorem pow_restrict {S : Scheme.{u}} {G H : GroupScheme S} (t : H ⟶ G) {θ : Aut G}
    {α : Aut H} (h : t ≫ θ.asIso.hom = α.asIso.hom ≫ t) (m : ℕ) :
    t ≫ (θ ^ m).asIso.hom = (α ^ m).asIso.hom ≫ t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, Aut.mul_asIso, Aut.mul_asIso, Iso.trans_hom, Iso.trans_hom,
      ← Category.assoc, h, Category.assoc, ih, ← Category.assoc]

theorem pow_eq_one_of_restrict {S : Scheme.{u}} {G H : GroupScheme S} (t : H ⟶ G)
    [Mono t.hom.hom] {θ : Aut G} {α : Aut H} (h : t ≫ θ.asIso.hom = α.asIso.hom ≫ t)
    {n : ℕ} (hn : θ ^ n = 1) : α ^ n = 1 := by
  have h1 := pow_restrict t h n
  rw [hn, Aut.one_asIso, Iso.refl_hom, Category.comp_id] at h1
  have h2 : (α ^ n).asIso.hom = 𝟙 H :=
    FixedLeviCentralizerProof.cancel_mono_hom t (by rw [Category.id_comp]; exact h1.symm)
  exact Aut.ext (Iso.ext h2)

theorem mono_of_isConnectedFixed {k : Type u} [Field k]
    {G D : GroupScheme (Spec (CommRingCat.of k))} {α : Aut G} {i : D ⟶ G}
    (hi : IsConnectedFixed α i) : Mono i.hom.hom := by
  obtain ⟨-, C, f, j, hf, hj, rfl⟩ := hi
  have : IsOpenImmersion j.hom.hom.left := hj
  have : Mono j.hom.hom := Over.mono_of_mono_left _
  have : Mono f.hom.hom := hf.1
  show Mono (j.hom.hom ≫ f.hom.hom)
  infer_instance

end Period

section Comparison

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

/-- The comparison, assuming the integral geometric quotient and the
fixed-to-quotient isogeny. -/
theorem comparison_of (hq : DiagramGeometricQuotientStatement.{0})
    (hf : DiagramFixedIsogenyStatement.{0}) (Q : DiagramUnramified O ε)
    {A A' : BasedDatum.{0,0,0}} (C : DiagramReferenceCoordinates D A A') :
    Nonempty (C.Comparison Q) := by
  obtain ⟨n, hn, hp, hθ⟩ := O.tame
  have : Mono D.t.hom.hom := IsClosedSubgroup.mono_overHom D.maxT.2.1
  have : Mono Q.pair.s.hom.hom := IsClosedSubgroup.mono_overHom Q.pair.maxS.2.1
  have hα : D.α ^ n = 1 := pow_eq_one_of_restrict D.t D.restrict hθ
  have hβ : Q.pair.β ^ n = 1 := pow_eq_one_of_restrict Q.pair.s Q.pair.restrict hθ
  have : IsAffineHom Q.pair.S.toGrp.X.hom :=
    Q.pair.maxS.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffineHom Q.pair.B.toGrp.X.hom :=
    Q.pair.maxB.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffineHom Q.torus.W.toGrp.X.hom :=
    Q.torus.maximal.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  obtain ⟨R⟩ := hf Q.pair.maxS.1 Q.pair.maxB.1 Q.torus.maximal.1 Q.pair.β n hn hβ Q.torus.w
    Q.pair.π Q.torus.fixed Q.pair.quotient
  have hK := Q.torus.fixed.baseChange (algebraBaseMap F (SeparableClosure F))
  have : Mono ((𝔹).map Q.torus.w).hom.hom := mono_of_isConnectedFixed hK
  have hw : (𝔹).map Q.torus.w ≫ (𝔹).map Q.pair.β.asIso.hom = (𝔹).map Q.torus.w := by
    have h := FixedLeviCentralizerProof.comp_hom_eq_of_isConnectedFixed hK
    rw [CategoryTheory.Functor.mapAut_apply_asIso, CategoryTheory.Functor.mapIso_hom] at h
    exact h
  have hlift : ∀ g : cocharacterLattice ((𝕋).obj Q.pair.S),
      diagramPush ((𝔹).map Q.pair.β.asIso.hom) g = g →
        ∃ y, diagramPush ((𝔹).map Q.torus.w) y = g := by
    intro g hg
    have : ConnectedSpace (Gm (Spec (CommRingCat.of (SeparableClosure F)))).toGrp.X.left :=
      isSplitTorus_gm.connectedSpace
    obtain ⟨g', hg'⟩ := FixedLeviCentralizerProof.exists_lift_of_isConnectedFixed hK
      (CommGroupScheme.groupHom g) (by
        rw [CategoryTheory.Functor.mapAut_apply_asIso, CategoryTheory.Functor.mapIso_hom]
        exact congrArg CommGroupScheme.groupHom hg)
    exact ⟨Additive.ofMul g', Additive.toMul.injective hg'⟩
  have hinj : Function.Injective (C.fixed Q) := by
    change Function.Injective (C.source.symm ∘
      diagramPush ((𝔹).map Q.torus.w ≫ CommGroupScheme.groupHom Q.pair.c.hom))
    exact C.source.symm.injective.comp
      (push_comp_injective _ _ (push_injective _) (push_bijective Q.pair.c).1)
  have himage : ∀ x, x ∈ LinearMap.range (C.fixed Q) ↔ diagramTwist (D := A) C.θ x = x :=
    fun x => fixed_image C.source (diagramTwist (D := A) C.θ) ((𝔹).map Q.torus.w)
      (CommGroupScheme.groupHom Q.pair.c.hom) (CommGroupScheme.groupHom Q.pair.c.inv)
      (congrArg Additive.toMul Q.pair.c.hom_inv_id) (congrArg Additive.toMul Q.pair.c.inv_hom_id)
      ((𝔹).map Q.pair.β.asIso.hom) ((𝔹).map D.α.asIso.hom) Q.intertwine hw hlift C.action x
  have hbij : Function.Bijective (C.endoscopic Q) := by
    change Function.Bijective (C.target.symm ∘
      diagramPush (CommGroupScheme.groupHom Q.pair.d.hom))
    exact C.target.symm.bijective.comp (push_bijective Q.pair.d)
  have hsq : ∀ x, C.projection (C.fixed Q x) =
      C.endoscopic Q (diagramPush ((𝔹).map (Q.torus.w ≫ Q.pair.π)) x) := by
    intro x
    change C.target.symm (diagramPush D.ξ (C.source (C.source.symm (diagramPush
      ((𝔹).map Q.torus.w ≫ CommGroupScheme.groupHom Q.pair.c.hom) x)))) =
      C.target.symm (diagramPush (CommGroupScheme.groupHom Q.pair.d.hom)
        (diagramPush ((𝔹).map (Q.torus.w ≫ Q.pair.π)) x))
    exact (congrArg (fun z => C.target.symm (diagramPush D.ξ z))
      (C.source.apply_symm_apply _)).trans (congrArg C.target.symm
        (square_aux ((𝔹).map Q.torus.w) ((𝔹).map Q.pair.π) ((𝔹).map (Q.torus.w ≫ Q.pair.π))
          (CommGroupScheme.groupHom Q.pair.c.hom) D.ξ (CommGroupScheme.groupHom Q.pair.d.hom)
          (CommGroupScheme.groupHom Q.pair.d.inv) (CategoryTheory.Functor.map_comp _ _ _)
          Q.pair.compare (congrArg Additive.toMul Q.pair.d.inv_hom_id) x))
  obtain ⟨hs, -, hk⟩ := hq (K := SeparableClosure F) D.maxT.1 D.maxU.1 D.α n hn hα D.ξ
    D.quotient
  have hQ := quotient_of C.source C.target (diagramTwist (D := A) C.θ) _ C.action D.ξ hs hk
  have hquot : DiagramTorusQuotient A A' C.θ n C.projection :=
    ⟨hn, twist_pow_eq_one C.source (diagramTwist (D := A) C.θ) D.α C.action hα, hQ.1, hQ.2⟩
  have hR : (𝔹).map R.r ≫ (𝔹).map (Q.torus.w ≫ Q.pair.π) =
      (𝔹).map (CommGroupScheme.groupHom (n • 𝟙 Q.pair.B)) := by
    rw [← CategoryTheory.Functor.map_comp, R.right]
  have hnorm : ∀ (k : Type) [Field k] [CharZero k],
      ∃ j, IsDiagramInverse (D := A) (D' := A') k C.θ C.projection j ∧
        ∀ y, (n : k) • j ((1 : k) ⊗ₜ[ℤ] C.endoscopic Q y) =
          (1 : k) ⊗ₜ[ℤ] C.fixed Q (diagramPush ((𝔹).map R.r) y) := by
    intro k _ _
    have hunit : IsUnit (n : k) := (Nat.cast_ne_zero.2 hn.ne').isUnit
    obtain ⟨-, -, hT⟩ := diagramTorus.{0} C.θ n C.projection hquot
    obtain ⟨⟨j, hj, -⟩, hall⟩ := hT k hunit
    refine ⟨j, hj, fun y => ?_⟩
    have hπx : C.projection (C.fixed Q (diagramPush ((𝔹).map R.r) y)) =
        n • C.endoscopic Q y :=
      (hsq _).trans (by rw [push_square_nsmul n _ _ hR y, map_nsmul])
    have hx0 : diagramTwist (D := A) C.θ (C.fixed Q (diagramPush ((𝔹).map R.r) y)) =
        C.fixed Q (diagramPush ((𝔹).map R.r) y) := (himage _).1 ⟨_, rfl⟩
    have hfix := (hall j hj).2 ((1 : k) ⊗ₜ[ℤ] C.fixed Q (diagramPush ((𝔹).map R.r) y))
      (by rw [LinearMap.baseChange_tmul, LinearEquiv.coe_coe, hx0])
    rw [LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap, hπx] at hfix
    rw [← hfix, Nat.cast_smul_eq_nsmul, ← map_nsmul j]
    congr 1
    exact (map_nsmul (TensorProduct.mk ℤ k A'.Y (1 : k)) n _).symm
  exact ⟨⟨hinj, himage, hbij, hsq, n, hp, hβ, hquot, R, hnorm⟩⟩

end Comparison

end DiagramUnramifiedCoordinatesProof

open DiagramUnramifiedCoordinatesProof in
/-- Every set of reference coordinates of an unramified diagram compares the fixed and
endoscopic cocharacter maps with the reference projection. -/
theorem diagramUnramifiedCoordinates : DiagramUnramifiedCoordinatesStatement.{v} :=
  fun Q _ _ C => comparison_of diagramGeometricQuotient.{0} diagramFixedIsogeny.{0} Q C

end Langlands.Endoscopy.Weighted
