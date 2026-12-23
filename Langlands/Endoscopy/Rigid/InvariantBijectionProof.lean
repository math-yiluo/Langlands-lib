import Langlands.Endoscopy.Rigid.InnerTwistClassificationIff
import Langlands.Endoscopy.Rigid.InnerTwistExistence

/-! # The invariant `inv(δ, δ̇')` classifies `𝒞_Z(δ)` (Kaletha 2016, §5.1) -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]
  {W : UExtension F K} {G Z : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ G}

namespace RigidInnerTwist

/-- Two rigid inner twists of a connected reductive group whose cocycles satisfy
`z₂(w) = b z₁(w) w(b)⁻¹` are isomorphic by an isomorphism `(f, b)` with the prescribed element
`b`: the local isomorphism `ψ₂ ∘ Ad(b) ∘ ψ₁⁻¹` is Galois equivariant and descends to `F`. -/
theorem exists_iso_of_cocycle_eq [IsAlgClosed K] [Algebra.IsAlgebraic F K]
    (hG : IsConnectedReductive G) {t₁ t₂ : RigidInnerTwist W G z}
    (b : G.affinePoints (CommAlgCat.of F K))
    (hb : ∀ w, t₂.cocycle.val.val w = b * t₁.cocycle.val.val w * W.proj w • b⁻¹) :
    ∃ e : Iso t₁ t₂, e.element = b := by
  have h₁ := t₁.isConnectedReductive_target hG
  have h₂ := t₂.isConnectedReductive_target hG
  have := h₁.smooth
  have := h₁.isAffineHom
  have := h₂.smooth
  have := h₂.isAffineHom
  let φ := localConjComposite t₁.iso t₂.iso b
  have hφ1 : ∀ x, isoPoints φ x =
      isoPoints t₂.iso (b * (isoPoints t₁.iso).symm x * b⁻¹) := by
    intro x
    change t₂.iso.toFun (𝟙 _) ((𝟙 _ ≫ b) * (t₁.iso.toFun (𝟙 _)).symm x * (𝟙 _ ≫ b)⁻¹) = _
    rw [Category.id_comp]
    rfl
  have hequiv : ∀ (σ : K ≃ₐ[F] K) x, σ • isoPoints φ (σ⁻¹ • x) = isoPoints φ x := by
    intro σ x
    obtain ⟨w, rfl⟩ := W.surjective_proj σ
    rw [hφ1, hφ1]
    have hx := t₁.twist w (W.proj w • (isoPoints t₁.iso).symm ((W.proj w)⁻¹ • x))
    rw [inv_smul_smul, MulEquiv.apply_symm_apply, smul_inv_smul] at hx
    rw [← inv_smul_smul (W.proj w) (b * (isoPoints t₁.iso).symm ((W.proj w)⁻¹ • x) * b⁻¹),
      t₂.twist_apply w, hx, hb w]
    simp only [smul_mul', smul_inv']
    congr 1
    group
  have hφ : ∀ σ : K ≃ₐ[F] K, φ.refine (GaloisCocycle.arrow F K σ) = φ := fun σ =>
    localGroupIso_eq_of_isoPoints (fun x => by
      change φ.toFun (𝟙 _ ≫ GaloisCocycle.arrow F K σ) x = isoPoints φ x
      rw [Category.id_comp, localGroupIso_toFun_arrow, hequiv])
  let f : (baseChange (algebraBaseMap F K)).obj t₁.target ⟶
      (baseChange (algebraBaseMap F K)).obj t₂.target := φ.toBaseChangeIso.hom
  have : IsIso f := inferInstanceAs (IsIso φ.toBaseChangeIso.hom)
  have hf : ∀ σ : K ≃ₐ[F] K,
      (baseChange (galoisBaseMap F K σ)).map f ≫
          (descentBaseChangeIso (algebraBaseMap F K) (galoisBaseMap F K σ)
            (galoisBaseMap_over F K σ) t₂.target).hom =
        (descentBaseChangeIso (algebraBaseMap F K) (galoisBaseMap F K σ)
          (galoisBaseMap_over F K σ) t₁.target).hom ≫ f := by
    intro σ
    have h0 := LocalGroupIso.toBaseChangeIso_refine φ (GaloisCocycle.arrow F K σ)
    rw [hφ σ] at h0
    have h := congrArg (fun i => i.hom) h0
    simp only [Descent.pullIso_hom] at h
    change f = (Descent.pullbackComparison (algebraBaseMap F K) (galoisBaseMap F K σ)
        (algebraBaseMap F K) (galoisBaseMap_over F K σ) t₁.target).inv ≫
          (baseChange (galoisBaseMap F K σ)).map f ≫
            (Descent.pullbackComparison (algebraBaseMap F K) (galoisBaseMap F K σ)
              (algebraBaseMap F K) (galoisBaseMap_over F K σ) t₂.target).hom at h
    change _ = (Descent.pullbackComparison (algebraBaseMap F K) (galoisBaseMap F K σ)
        (algebraBaseMap F K) (galoisBaseMap_over F K σ) t₁.target).hom ≫ f
    conv_rhs => rw [h]
    rw [Iso.hom_inv_id_assoc]
    rfl
  let e := Descent.GaloisHom.iso f hf
  have he : φ = LocalGroupIso.ofIso e (pointTest F K) := by
    have hb' : (LocalGroupIso.ofIso e (pointTest F K)).toBaseChangeIso = φ.toBaseChangeIso := by
      rw [localGroupIso_ofIso_toBaseChangeIso]
      apply Iso.ext
      exact Descent.GaloisHom.baseChange_iso_hom f hf
    calc φ = LocalGroupIso.ofBaseChangeIso φ.toBaseChangeIso :=
          (LocalGroupIso.ofBaseChangeIso_toBaseChangeIso φ).symm
      _ = LocalGroupIso.ofBaseChangeIso (LocalGroupIso.ofIso e (pointTest F K)).toBaseChangeIso := by
          rw [hb']
      _ = _ := LocalGroupIso.ofBaseChangeIso_toBaseChangeIso _
  refine ⟨⟨e, b, hb, fun x => ?_⟩, rfl⟩
  have hx := hφ1 (isoPoints t₁.iso x)
  rw [MulEquiv.symm_apply_apply, he] at hx
  exact hx.symm

end RigidInnerTwist

/-- A rigid cocycle with values in the centralizer `S(K)` of `δ`, seen as a rigid cocycle with
values in `G(K)`: the map `H¹(u → W, Z → S) → H¹(u → W, Z → G)` on cocycles. -/
def centralizerRigidCocycle (δ : RationalPoint K G)
    (s : RigidCocycle W ↥(pointCentralizer δ.val)
      ((pointSubgroup K z).subgroupOf (pointCentralizer δ.val))) :
    RigidCocycle W (G.affinePoints (CommAlgCat.of F K)) (pointSubgroup K z) :=
  mapRigidCocycle W (pointCentralizer δ.val).subtype (fun _ _ => rfl)
    (fun _ hg => Subgroup.mem_subgroupOf.mp hg) s

theorem centralizerRigidCocycle_apply (δ : RationalPoint K G)
    (s : RigidCocycle W ↥(pointCentralizer δ.val)
      ((pointSubgroup K z).subgroupOf (pointCentralizer δ.val))) (w : W.carrier) :
    (centralizerRigidCocycle δ s).val.val w = (s.val.val w).val := rfl

/-- For a rigid inner twist `(ψ, z)` whose cocycle takes values in the centralizer of the rational
point `δ`, the point `ψ(δ)` is rational, and `(ψ, z, ψ(δ))` with conjugating element `1` is an
object of `𝒞_Z(δ)`. -/
def StableConjugate.ofCentralizer (t : RigidInnerTwist W G z) (δ : RationalPoint K G)
    (ht : ∀ w, t.cocycle.val.val w ∈ pointCentralizer δ.val) : StableConjugate t δ where
  point := isoPoints t.iso δ.val
  rational σ := by
    obtain ⟨w, rfl⟩ := W.surjective_proj σ
    have h := t.twist_apply w δ.val
    rw [δ.property] at h
    rw [h]
    congr 1
    have hc := Subgroup.mem_centralizer_iff.mp (ht w) δ.val (Set.mem_singleton _)
    rw [← hc, mul_inv_cancel_right]
  conj := 1
  conj_eq := by rw [one_mul, inv_one, mul_one]
  smooth := by
    have : (fun σ : K ≃ₐ[F] K => σ • (1 : G.affinePoints (CommAlgCat.of F K))) = fun _ => 1 :=
      funext fun σ => smul_one σ
    rw [this]
    exact IsLocallyConstant.const 1

/-- **Surjectivity of `inv`** (Kaletha 2016, §5.1). Every class of `H¹(u → W, Z → S)` is the
invariant of an object of `𝒞_Z(δ)`: twisting `G` by a representative cocycle with values in the
centralizer `S` of `δ` keeps `δ` rational. -/
theorem exists_stableConjugate_invariant_eq [Mono z.hom.hom] [Algebra.IsAlgebraic F K]
    (hG : IsConnectedReductive G) (hZ : IsFinite Z.X.hom) (hz : IsCentral z)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    (δ : RationalPoint K G)
    (x : RigidH1 W ↥(pointCentralizer δ.val)
      ((pointSubgroup K z).subgroupOf (pointCentralizer δ.val))) :
    ∃ (t : RigidInnerTwist W G z) (d : StableConjugate t δ),
      IsConnectedReductive t.target ∧ invariant hz hsurj d = x := by
  induction x using Quotient.ind with
  | _ s =>
    obtain ⟨t, -, ht⟩ := exists_rigidInnerTwist_of_cocycle W hG.isAffineHom hZ.toIsAffineHom hz
      (centralizerRigidCocycle δ s)
    have hval : ∀ w, t.cocycle.val.val w = (s.val.val w).val := fun w => by
      rw [ht, centralizerRigidCocycle_apply]
    have hmem : ∀ w, t.cocycle.val.val w ∈ pointCentralizer δ.val := fun w => by
      rw [hval]
      exact (s.val.val w).property
    refine ⟨t, StableConjugate.ofCentralizer t δ hmem, t.isConnectedReductive_target hG, ?_⟩
    refine Quotient.sound ⟨1, fun w => Subtype.ext ?_⟩
    change (s.val.val w).val =
      (1 : G.affinePoints (CommAlgCat.of F K))⁻¹ *
        ((1 : G.affinePoints (CommAlgCat.of F K))⁻¹ * t.cocycle.val.val w *
          W.proj w • (1 : G.affinePoints (CommAlgCat.of F K))) *
        W.proj w • (1 : G.affinePoints (CommAlgCat.of F K))
    rw [inv_one, one_mul, one_mul, smul_one, mul_one, mul_one, hval]

/-- **Injectivity of `inv`** (Kaletha 2016, §5.1). Two objects `δ̇'₁, δ̇'₂` of `𝒞_Z(δ)` with the
same invariant are isomorphic: if `g₂⁻¹ z₂(w) w(g₂) = s⁻¹ g₁⁻¹ z₁(w) w(g₁) w(s)` with `s ∈ S(K)`,
the isomorphism with element `g₂ s⁻¹ g₁⁻¹` carries `δ'₁` to `δ'₂`. -/
theorem exists_iso_of_invariant_eq [IsAlgClosed K] [Algebra.IsAlgebraic F K]
    (hG : IsConnectedReductive G) (hz : IsCentral z)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    {δ : RationalPoint K G} {t₁ t₂ : RigidInnerTwist W G z}
    (d₁ : StableConjugate t₁ δ) (d₂ : StableConjugate t₂ δ)
    (h : invariant hz hsurj d₁ = invariant hz hsurj d₂) :
    ∃ e : RigidInnerTwist.Iso t₁ t₂,
      t₁.target.affinePointsTarget e.hom.hom (CommAlgCat.of F K) d₁.point = d₂.point := by
  obtain ⟨a, ha⟩ := Quotient.exact h
  have ha' : ∀ w, d₂.conj⁻¹ * t₂.cocycle.val.val w * W.proj w • d₂.conj =
      a.val⁻¹ * (d₁.conj⁻¹ * t₁.cocycle.val.val w * W.proj w • d₁.conj) * W.proj w • a.val :=
    fun w => congrArg Subtype.val (ha w)
  obtain ⟨e, he⟩ := RigidInnerTwist.exists_iso_of_cocycle_eq hG (t₁ := t₁) (t₂ := t₂)
    (d₂.conj * a.val⁻¹ * d₁.conj⁻¹)
    (fun w => by
      calc t₂.cocycle.val.val w =
          d₂.conj * (d₂.conj⁻¹ * t₂.cocycle.val.val w * W.proj w • d₂.conj) *
            (W.proj w • d₂.conj)⁻¹ := by group
        _ = d₂.conj * (a.val⁻¹ * (d₁.conj⁻¹ * t₁.cocycle.val.val w * W.proj w • d₁.conj) *
            W.proj w • a.val) * (W.proj w • d₂.conj)⁻¹ := by rw [ha' w]
        _ = _ := by
          simp only [mul_inv_rev, inv_inv, smul_mul', smul_inv']
          group)
  refine ⟨e, ?_⟩
  rw [← d₁.conj_eq, ← e.comm, he, ← d₂.conj_eq]
  congr 1
  have hc := Subgroup.mem_centralizer_iff.mp a.property δ.val (Set.mem_singleton _)
  calc d₂.conj * a.val⁻¹ * d₁.conj⁻¹ * (d₁.conj * δ.val * d₁.conj⁻¹) *
        (d₂.conj * a.val⁻¹ * d₁.conj⁻¹)⁻¹ = d₂.conj * (a.val⁻¹ * (δ.val * a.val)) * d₂.conj⁻¹ := by
        group
    _ = d₂.conj * δ.val * d₂.conj⁻¹ := by rw [hc, inv_mul_cancel_left]

/-- **Kaletha 2016, §5.1.** For a rational point `δ` of a connected reductive group `G` with
centralizer `S`, the invariant `δ̇' ↦ inv(δ, δ̇')` is a bijection from the isomorphism classes of
`𝒞_Z(δ)` onto `H¹(u → W, Z → S)`. -/
theorem invariantBijection : InvariantBijectionStatement.{u} := by
  intro F K _ _ _ _ _ W G Z z _ hG hZ hz hsurj δ
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : IsAlgClosed K := IsSepClosed.isAlgClosed_of_perfectField K
  have : Algebra.IsAlgebraic F K := inferInstance
  exact ⟨fun x => exists_stableConjugate_invariant_eq hG hZ hz hsurj δ x,
    fun t₁ t₂ d₁ d₂ h => exists_iso_of_invariant_eq hG hz hsurj d₁ d₂ h⟩

end Langlands.Endoscopy.Rigid
