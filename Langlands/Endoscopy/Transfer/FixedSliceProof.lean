import Langlands.Endoscopy.Transfer.FixedSlice
import Langlands.Endoscopy.Weighted.UniformOuterSupportProof

/-! # Recovering the semisimple point on a fixed slice -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Polynomial
open scoped CategoryTheory.MonObj Matrix
namespace Langlands.Endoscopy.Transfer.Descent
open Langlands.GroupScheme QuotientIntegration SimultaneousTransfer Weighted.Unramified
open scoped SimultaneousTransfer.PointInstances
universe u

namespace FixedSlice
section Linear
open Weighted.Unramified.TwistLinearization
variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
  {G : Type u} [Group G] [TopologicalSpace G] {n : ℕ}

/-- Evaluation at the identity segment followed by projection onto the
first coordinate recovers the original closed embedding, including inverses. -/
private theorem faithful (σ : G ≃* G) (ρ : G →* (Matrix (Fin n) (Fin n) F)ˣ)
    (hσ : Continuous σ) (hρ : IsClosedEmbedding ρ) (d : ℕ) (hd : 0 < d) {m : ℕ}
    (b : Module.Basis (Fin m) F (seqSpan σ ρ d)) :
    let f := fun g => LinearMap.toMatrixAlgEquiv b (leftHom σ ρ d g)
    Function.Injective f ∧ IsProperMap f := by
  intro f
  let V := seqSpan σ ρ d
  let x : V := ⟨seqHom σ ρ d 1, seqHom_mem σ ρ d 1⟩
  let P : (Fin m → F) →ₗ[F] Ambient F n d := V.subtype ∘ₗ b.equivFun.symm.toLinearMap
  let read := fun A : Matrix (Fin m) (Fin m) F => P (A *ᵥ b.repr x) ⟨0, hd⟩
  have key (g : G) : read (f g) = coeffHom ρ g := by
    have e : f g *ᵥ b.repr x = b.repr (leftHom σ ρ d g x) :=
      LinearMap.toMatrix_mulVec_repr b b _ _
    unfold read
    rw [e, ← Module.Basis.equivFun_apply]
    simp only [P, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, Submodule.subtype_apply, leftHom_apply_coe]
    simp [x, seqHom_apply]
  let eval := fun A => ((read A).1, MulOpposite.op (read A).2.1ᵀ)
  have he : eval ∘ f = Units.embedProduct _ ∘ ρ := by
    funext g
    simp [eval, key, coeffHom_apply, Units.embedProduct_apply]
  have hc := Units.isClosedEmbedding_embedProduct.comp hρ
  rw [← he] at hc
  refine ⟨Function.Injective.of_comp hc.injective, ?_⟩
  have hmod : IsModuleTopology F (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (IsModuleTopology F (Fin n → Fin n → F))
  have hseq : Continuous (seqHom σ ρ d) :=
    continuous_pi fun j => (continuous_coeffHom hρ.continuous).comp (hσ.iterate j)
  have hf : Continuous f := by
    refine continuous_matrix fun i j => ?_
    obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_extend (b.coord i)
    have heq (g : G) : f g i j = ℓ (seqHom σ ρ d g * (b j : Ambient F n d)) := by
      unfold f
      rw [LinearMap.toMatrixAlgEquiv_apply, ← Module.Basis.coord_apply, ← hℓ]
      rfl
    simp_rw [heq]
    exact (IsModuleTopology.continuous_of_linearMap ℓ).comp (hseq.mul continuous_const)
  have hr : Continuous read := (continuous_apply (⟨0, hd⟩ : Fin d)).comp
    ((LinearMap.continuous_on_pi P).comp (continuous_id.matrix_mulVec continuous_const))
  have hev : Continuous eval := (continuous_fst.comp hr).prodMk (MulOpposite.continuous_op.comp
    ((continuous_fst.comp (continuous_snd.comp hr)).matrix_transpose))
  exact isProperMap_of_comp_of_t2 hf hev hc.isProperMap

private theorem realize (σ : G ≃* G) (ρ : G →* (Matrix (Fin n) (Fin n) F)ˣ)
    (q : F[X]) (hσ : Continuous σ) (hρ : IsClosedEmbedding ρ) (hq : q.Monic)
    (hs : q.Separable) (h1 : q.eval 1 = 0)
    (hrec : ∀ g : G, ∑ i ∈ q.support, q.coeff i • (ρ (σ^[i] g)).val = 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ (τ : G →* (Matrix (Fin m) (Fin m) F)ˣ)
      (S : (Matrix (Fin m) (Fin m) F)ˣ),
      Function.Injective (fun g => (τ g).val) ∧ IsProperMap (fun g => (τ g).val) ∧
      (Algebra.lmul F (Matrix (Fin m) (Fin m) F) S.val).IsSemisimple ∧
      ∀ g, S * τ g = τ (σ g) * S := by
  have hd : 0 < q.natDegree := (Monic.natDegree_pos hq).mpr (by rintro rfl; simp at h1)
  let V := seqSpan σ ρ q.natDegree
  let b := Module.finBasis F V
  let e := LinearMap.toMatrixAlgEquiv b
  let T := shiftRestrict σ ρ q hq h1 hrec
  have hsurj : Function.Surjective T := shiftRestrict_surjective σ ρ q hq h1 hrec
  have hu : IsUnit T := (Module.End.isUnit_iff T).mpr ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
  let τ := (e.toRingEquiv.toMonoidHom.comp (leftHom σ ρ q.natDegree)).toHomUnits
  obtain ⟨inj, proper⟩ := faithful σ ρ hσ hρ q.natDegree hd b
  refine ⟨Module.finrank F V, ?_, τ, (hu.map e).unit, inj, proper, ?_, ?_⟩
  · refine Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨seqHom σ ρ _ 1, seqHom_mem σ ρ _ 1⟩, fun h => ?_⟩
    have hh := congrArg (fun x : V => (x.val ⟨0, hd⟩).2.2) h
    simp at hh
  · apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hs.squarefree
    have hT : aeval T q = 0 := aeval_shiftRestrict σ ρ q hq h1 hrec
    rw [aeval_algHom_apply, IsUnit.unit_spec, aeval_algHom_apply, hT, map_zero, map_zero]
  · intro g
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, IsUnit.unit_spec]
    change e T * e (leftHom σ ρ _ g) = e (leftHom σ ρ _ (σ g)) * e T
    rw [← map_mul, ← map_mul]
    exact congrArg e (shiftRestrict_mul_leftHom σ ρ q hq h1 hrec g)

end Linear

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- A continuous matrix function on the ambient group recovers the matrix of
any conjugate of the fixed point from the corresponding conjugate of the slice. -/
private theorem recover (θ : G ≅ G) (p : rationalPoints G) (m : SemisimpleModel θ p)
    (hG : IsConnectedReductive G) (hθ : FiniteGeometricOuterOrder θ) :
    ∃ n : ℕ, ∃ i r : rationalPoints G → Matrix (Fin n) (Fin n) F,
      Function.Injective i ∧ IsProperMap i ∧ Continuous r ∧
      ∀ᶠ z in 𝓝 (1 : rationalPoints G), z ∈ (rationalTwist θ).centralizer p →
        ∀ g, r ((rationalTwist θ).conj g (z * p)) = i ((rationalTwist θ).conj g p) := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  obtain ⟨N, ρ, hρ⟩ := affineLinearEmbeddingStatement.{u} F G inferInstance inferInstance
  obtain ⟨q, hm, hs, -, h1, hrec⟩ := twistRecurrence F G θ p hG hθ m.semisimple N ρ
  let σ := rationalPoints.mapEquiv (adjointAt θ p)
  have hc : Continuous σ := continuous_rationalPoints_map (adjointAt θ p).hom
  obtain ⟨n, hn, τ, S, inj, proper, semi, intertwine⟩ :=
    realize σ ρ.rationalMatrix q hc (ρ.isClosedEmbedding_rationalMatrix hρ) hm hs h1 hrec
  let : NeZero n := ⟨hn.ne'⟩
  let : IsModuleTopology F (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (IsModuleTopology F (Fin n → Fin n → F))
  let j := fun x : rationalPoints G => (τ (x * p⁻¹)).val
  let i := fun x => j x * S.val
  have hj : IsProperMap j := proper.comp (Homeomorph.mulRight p⁻¹).isProperMap
  have his (x : rationalPoints G) : i (x * p) = (τ x).val * S.val := by
    simp only [i, j, mul_inv_cancel_right]
  have hip : i p = S.val := by simp [i, j]
  have twist (g x : rationalPoints G) :
      i ((rationalTwist θ).conj g x) = ((τ g)⁻¹).val * i x * (τ g).val := by
    have h : (rationalTwist θ).conj g x * p⁻¹ = g⁻¹ * (x * p⁻¹) * σ g := by
      unfold σ
      rw [rationalTwist_conj_eq, mapEquiv_adjointAt_apply]
      group
    unfold i j
    rw [h, map_mul, map_mul, map_inv, ← Units.val_mul, mul_assoc, ← intertwine]
    simp only [Units.val_mul, mul_assoc]
  obtain ⟨R, hR, equiv, fixed⟩ := fixedSelector F (Matrix (Fin n) (Fin n) F)
    S.val S.val semi (Commute.refl _) ⟨1, by simp⟩
  have hi : Continuous i := hj.continuous.mul continuous_const
  have back (x) : i x * (S⁻¹).val = j x := by simp [i, mul_assoc]
  refine ⟨n, i, R ∘ i, ?_, ?_, hR.comp hi, ?_⟩
  · intro x y he
    have e : j x = j y := by rw [← back, ← back y, he]
    exact mul_right_cancel (inj e)
  · apply isProperMap_of_comp_of_t2 hi (g := fun a => a * (S⁻¹).val) (continuous_id.mul continuous_const)
    rw [show (fun a => a * (S⁻¹).val) ∘ i = j from funext back]
    exact hj
  · have ht : Tendsto (fun z => i (z * p)) (𝓝 1) (𝓝 S.val) := by
      have hcont : Continuous (fun z => i (z * p)) := hi.comp (continuous_id.mul continuous_const)
      simpa only [one_mul, hip] using hcont.tendsto 1
    filter_upwards [ht.eventually fixed] with z hz
    intro hzc g
    have hσ : σ z = z := by
      have e : z⁻¹ * p * rationalPoints.mapEquiv θ z = p := hzc
      unfold σ
      have e' : z⁻¹ * (p * rationalPoints.mapEquiv θ z) = p := by rw [← mul_assoc]; exact e
      rw [mapEquiv_adjointAt_apply, inv_mul_eq_iff_eq_mul.mp e', mul_inv_cancel_right]
    have hcomm : Commute S.val (τ z).val := by
      change S.val * (τ z).val = (τ z).val * S.val
      rw [← Units.val_mul, intertwine, hσ, Units.val_mul]
    have hr : R (i (z * p)) = S.val := hz (by rw [his]; exact hcomm.mul_right (Commute.refl _))
    rw [Function.comp_apply, twist, equiv, hr, twist, hip]

/-- Saturate by conjugation, then pull back the recovered compact image
along the proper embedding and the proper orbit map. -/
private theorem saturate {A E : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [TopologicalSpace E] (θ : A ≃* A) (p : A) {L : Subgroup A}
    (hle : L ≤ (TwistedSpace.ofAut θ).centralizer p)
    (horb : IsProperMap (cosetOrbit (TwistedSpace.ofAut θ) p hle))
    {i r : A → E} (inj : Function.Injective i) (hi : IsProperMap i) (hr : Continuous r)
    (hev : ∀ᶠ z in 𝓝 (1 : A), z ∈ (TwistedSpace.ofAut θ).centralizer p →
      ∀ g, r ((TwistedSpace.ofAut θ).conj g (z * p)) = i ((TwistedSpace.ofAut θ).conj g p)) :
    let C := (TwistedSpace.ofAut θ).centralizer p
    ∃ U : Set A, IsOpen U ∧ 1 ∈ U ∧
      (∀ a ∈ C, ∀ z ∈ U, a⁻¹ * z * a ∈ U) ∧
      (∀ z ∈ U, z ∈ C → ∀ w ∈ U, w ∈ C →
        ∀ g, (TwistedSpace.ofAut θ).conj g (z * p) = w * p → g ∈ C) ∧
      ∀ H : Subgroup A, L ≤ H →
        ∀ K : Set A, IsCompact K →
          ∃ T : Set (LeftQuotient H), IsCompact T ∧
            ∀ z ∈ U, z ∈ C → ∀ g, (TwistedSpace.ofAut θ).conj g (z * p) ∈ K →
              leftQuotientMap H g ∈ T := by
  intro C
  have conj_eq (g x : A) : (TwistedSpace.ofAut θ).conj g x = g⁻¹ * x * θ g := rfl
  obtain ⟨V, hv, hV, h1⟩ := mem_nhds_iff.mp hev
  let U := ⋃ a : C, (fun z => a.val⁻¹ * z * a.val) ⁻¹' V
  have hU : IsOpen U := isOpen_iUnion fun a =>
    hV.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have hU1 : 1 ∈ U := Set.mem_iUnion.mpr ⟨1, by simpa using h1⟩
  have fix (a : C) : (TwistedSpace.ofAut θ).conj a.val p = p := a.property
  have key (z) (hz : z ∈ U) (hc : z ∈ C) (g) :
      r ((TwistedSpace.ofAut θ).conj g (z * p)) = i ((TwistedSpace.ofAut θ).conj g p) := by
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hz
    have hz' : a.val⁻¹ * z * a.val ∈ C := C.mul_mem (C.mul_mem (C.inv_mem a.property) hc) a.property
    have prod : a.val⁻¹ * z * a.val * p = (TwistedSpace.ofAut θ).conj a.val (z * p) := by
      calc
        _ = a.val⁻¹ * z * a.val * (a.val⁻¹ * p * θ a.val) :=
          congrArg (a.val⁻¹ * z * a.val * ·) (fix a).symm
        _ = _ := by rw [conj_eq]; group
    have e := hv ha hz' (a.val⁻¹ * g)
    rw [prod, ← TwistedSpace.conj_mul, mul_inv_cancel_left, TwistedSpace.conj_mul,
      show (TwistedSpace.ofAut θ).conj a.val⁻¹ p = p from fix a⁻¹] at e
    exact e
  refine ⟨U, hU, hU1, ?_, ?_, ?_⟩
  · intro a ha z hz
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hz
    refine Set.mem_iUnion.mpr ⟨⟨a⁻¹ * b.val, C.mul_mem (C.inv_mem ha) b.property⟩, ?_⟩
    change (a⁻¹ * b.val)⁻¹ * (a⁻¹ * z * a) * (a⁻¹ * b.val) ∈ V
    rw [show (a⁻¹ * b.val)⁻¹ * (a⁻¹ * z * a) * (a⁻¹ * b.val) = b.val⁻¹ * z * b.val by group]
    exact hb
  · intro z hz hzc w hw hwc g h
    change (TwistedSpace.ofAut θ).conj g p = p
    apply inj
    have e := key w hw hwc 1
    simp only [conj_eq, map_one, inv_one, one_mul, mul_one] at e
    rw [← key z hz hzc g, h, e]
  · intro H hH K hK
    let P := cosetOrbit (TwistedSpace.ofAut θ) p hle ⁻¹' (i ⁻¹' (r '' K))
    have hP : IsCompact P := horb.isCompact_preimage (hi.isCompact_preimage (hK.image hr))
    refine ⟨leftQuotientProjection hH '' P, hP.image (continuous_leftQuotientProjection hH), ?_⟩
    intro z hz hzc g hg
    exact ⟨leftQuotientMap L g, ⟨_, hg, key z hz hzc g⟩, rfl⟩

end FixedSlice

/-- A single invariant neighborhood controls coincidences and transport into
all compact sets, even for a disconnected twisted centralizer. -/
theorem fixedSlice : FixedSliceStatement.{u} := by
  intro F _ _ _ _ _ G _ _ _ θ p m hG hθ
  obtain ⟨n, i, r, inj, hi, hr, hev⟩ := FixedSlice.recover θ p m hG hθ
  have hle := (schemeCentralizer G θ p m.Z m.i m.represents).2.1
  exact FixedSlice.saturate (rationalPoints.mapEquiv θ) p hle
    (semisimpleOrbitProper G hG θ hθ p m hle) inj hi hr hev

end Langlands.Endoscopy.Transfer.Descent
