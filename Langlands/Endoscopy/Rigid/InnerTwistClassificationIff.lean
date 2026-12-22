import Langlands.Endoscopy.Rigid.InnerTwistStatement
import Langlands.GroupScheme.Descent.GaloisHom
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.GroupScheme.LocalGroupIsoBaseChangeNaturality
import Langlands.GroupScheme.Reductive.SemisimpleFieldReflectionProof
import Langlands.GroupScheme.Reductive.AlgebraicExtensionAscent
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.GroupScheme.Rational.FiniteGaloisTwistExistence
import Langlands.GroupScheme.Adjoint.ExistenceProof
import Langlands.GroupScheme.Adjoint.InnerAction
import Langlands.GroupScheme.GaloisCocycleConstruction
import Langlands.GroupScheme.GaloisCocycleFiniteRecovery
import Langlands.GroupScheme.RelativeInnerForm

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

section Points

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- The values of a local isomorphism at an invertible point of the cover are determined by
its values at the identity point. -/
theorem localGroupIso_toFun_eq_of_isIso {S : Scheme.{u}} {G H : GroupScheme S} {U : Over S}
    (ψ ψ' : LocalGroupIso G H U) (h : ∀ g, ψ.toFun (𝟙 U) g = ψ'.toFun (𝟙 U) g)
    {T : Over S} (a : T ⟶ U) [IsIso a] (x : T ⟶ G.X) : ψ.toFun a x = ψ'.toFun a x := by
  calc ψ.toFun a x = ψ.toFun (a ≫ 𝟙 U) (a ≫ (inv a ≫ x)) := by
        rw [Category.comp_id, IsIso.hom_inv_id_assoc]
    _ = a ≫ ψ.toFun (𝟙 U) (inv a ≫ x) := ψ.naturality _ _ _
    _ = a ≫ ψ'.toFun (𝟙 U) (inv a ≫ x) := by rw [h]
    _ = ψ'.toFun (a ≫ 𝟙 U) (a ≫ (inv a ≫ x)) := (ψ'.naturality _ _ _).symm
    _ = ψ'.toFun a x := by rw [Category.comp_id, IsIso.hom_inv_id_assoc]

/-- Over an algebraically closed field `K`, two maps from the base change to `K` of a smooth
`F`-scheme into the base change of a separated one agree once they agree on `K`-points. -/
theorem baseChange_hom_ext_rationalPoints [IsAlgClosed K]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [Smooth G.X.hom] [IsSeparated H.X.hom]
    (f g : ((baseChange (algebraBaseMap F K)).obj G).X ⟶ ((baseChange (algebraBaseMap F K)).obj H).X)
    (h : ∀ x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ ((baseChange (algebraBaseMap F K)).obj G).X,
      x ≫ f = x ≫ g) : f = g := by
  have : Smooth ((baseChange (algebraBaseMap F K)).obj G).X.hom := by
    change Smooth (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
    infer_instance
  have : IsReduced ((baseChange (algebraBaseMap F K)).obj G).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      ((baseChange (algebraBaseMap F K)).obj G).X.hom
  have : LocallyOfFiniteType ((baseChange (algebraBaseMap F K)).obj G).X.hom := inferInstance
  have : IsSeparated ((baseChange (algebraBaseMap F K)).obj H).X.hom := by
    change IsSeparated (Limits.pullback.snd H.X.hom (algebraBaseMap F K))
    infer_instance
  exact hom_ext_rationalPoints h

/-- Over an algebraically closed field `K`, a local isomorphism over `Spec K` of a smooth
group into a separated one is determined by its effect on `K`-points. -/
theorem localGroupIso_eq_of_isoPoints [IsAlgClosed K]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [Smooth G.X.hom] [IsSeparated H.X.hom]
    {ψ ψ' : LocalGroupIso G H (pointTest F K)}
    (h : ∀ g, isoPoints ψ g = isoPoints ψ' g) : ψ = ψ' := by
  have : IsIso (LocalGroupIso.baseChangeTestPoint (U := pointTest F K)
      (Over.mk (𝟙 (pointTest F K).left))) := by
    have : IsIso ((Over.forget _).map (LocalGroupIso.baseChangeTestPoint (U := pointTest F K)
        (Over.mk (𝟙 (pointTest F K).left)))) := by
      change IsIso (𝟙 _)
      infer_instance
    exact isIso_of_reflects_iso _ (Over.forget _)
  have hpts : ∀ x : Over.mk (𝟙 (pointTest F K).left) ⟶
      ((baseChange (pointTest F K).hom).obj G).X,
      x ≫ ψ.toBaseChangeIso.hom.hom.hom = x ≫ ψ'.toBaseChangeIso.hom.hom.hom := by
    intro x
    apply (baseChangePointsEquiv (pointTest F K).hom H (Over.mk (𝟙 (pointTest F K).left))).injective
    rw [LocalGroupIso.toBaseChangeIso_hom_points, LocalGroupIso.toBaseChangeIso_hom_points]
    exact localGroupIso_toFun_eq_of_isIso ψ ψ' h _ _
  have key : ψ.toBaseChangeIso.hom.hom.hom = ψ'.toBaseChangeIso.hom.hom.hom :=
    baseChange_hom_ext_rationalPoints (F := F) (K := K) (G := G) (H := H) _ _ hpts
  have hiso : ψ.toBaseChangeIso = ψ'.toBaseChangeIso := by
    apply Iso.ext
    apply hom_ext_points
    intro T x
    rw [key]
  calc ψ = LocalGroupIso.ofBaseChangeIso ψ.toBaseChangeIso :=
        (LocalGroupIso.ofBaseChangeIso_toBaseChangeIso ψ).symm
    _ = LocalGroupIso.ofBaseChangeIso ψ'.toBaseChangeIso := by rw [hiso]
    _ = ψ' := LocalGroupIso.ofBaseChangeIso_toBaseChangeIso ψ'

/-- The value of a local isomorphism over `Spec K` at the Galois point `Spec σ`, in terms of its
effect on `K`-points. -/
theorem localGroupIso_toFun_arrow {G H : GroupScheme (Spec (CommRingCat.of F))}
    (ψ : LocalGroupIso G H (pointTest F K)) (σ : K ≃ₐ[F] K) (y : G.affinePoints (CommAlgCat.of F K)) :
    ψ.toFun (GaloisCocycle.arrow F K σ) y = σ • isoPoints ψ (σ⁻¹ • y) := by
  have h1 : y = GaloisCocycle.arrow F K σ ≫ (σ⁻¹ • y) := by
    change y = σ • (σ⁻¹ • y)
    rw [smul_inv_smul]
  calc ψ.toFun (GaloisCocycle.arrow F K σ) y =
      ψ.toFun (GaloisCocycle.arrow F K σ ≫ 𝟙 _) (GaloisCocycle.arrow F K σ ≫ (σ⁻¹ • y)) := by
        rw [Category.comp_id, ← h1]
    _ = GaloisCocycle.arrow F K σ ≫ ψ.toFun (𝟙 _) (σ⁻¹ • y) := ψ.naturality _ _ _
    _ = σ • isoPoints ψ (σ⁻¹ • y) := rfl

/-- The constant local isomorphism of an isomorphism over `F` is its base change. -/
theorem localGroupIso_ofIso_toBaseChangeIso {S : Scheme.{u}} {G H : GroupScheme S}
    (e : G ≅ H) (U : Over S) :
    (LocalGroupIso.ofIso e U).toBaseChangeIso = (baseChange U.hom).mapIso e := by
  symm
  apply LocalGroupIso.toBaseChangeIso_unique
  intro T x
  exact Adjunction.homEquiv_naturality_right_symm _ _ _

/-- The local isomorphism `ψ₂ ∘ Ad(g) ∘ ψ₁⁻¹`. -/
def localConjComposite {S : Scheme.{u}} {G H₁ H₂ : GroupScheme S} {U : Over S}
    (ψ₁ : LocalGroupIso G H₁ U) (ψ₂ : LocalGroupIso G H₂ U) (g : U ⟶ G.X) :
    LocalGroupIso H₁ H₂ U where
  toFun b := (ψ₁.toFun b).symm.trans ((MulAut.conj (b ≫ g)).trans (ψ₂.toFun b))
  naturality t b x := by
    change ψ₂.toFun (t ≫ b) (((t ≫ b) ≫ g) * (ψ₁.toFun (t ≫ b)).symm (t ≫ x) *
        ((t ≫ b) ≫ g)⁻¹) = t ≫ ψ₂.toFun b ((b ≫ g) * (ψ₁.toFun b).symm x * (b ≫ g)⁻¹)
    have h1 : (ψ₁.toFun (t ≫ b)).symm (t ≫ x) = t ≫ (ψ₁.toFun b).symm x :=
      ψ₁.symm.naturality t b x
    rw [h1, ← ψ₂.naturality, MonObj.comp_mul, MonObj.comp_mul]
    simp only [GrpObj.comp_inv, Category.assoc]

/-- Unfolding `localConjComposite`. -/
theorem localConjComposite_toFun {S : Scheme.{u}} {G H₁ H₂ : GroupScheme S} {U : Over S}
    (ψ₁ : LocalGroupIso G H₁ U) (ψ₂ : LocalGroupIso G H₂ U) (g : U ⟶ G.X) {T : Over S}
    (b : T ⟶ U) (x : T ⟶ H₁.X) :
    (localConjComposite ψ₁ ψ₂ g).toFun b x =
      ψ₂.toFun b ((b ≫ g) * (ψ₁.toFun b).symm x * (b ≫ g)⁻¹) := rfl

end Points

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]
  {W : UExtension F K} {G Z : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ G}

namespace RigidInnerTwist

/-- The target of a rigid inner twist of a connected reductive group is connected reductive. -/
theorem isConnectedReductive_target [Algebra.IsAlgebraic F K] (t : RigidInnerTwist W G z)
    (hG : IsConnectedReductive G) : IsConnectedReductive t.target :=
  IsConnectedReductive.of_fieldExtension (K := K)
    (IsConnectedReductive.of_iso t.iso.toBaseChangeIso.symm
      (IsConnectedReductive.baseChange_of_algebraicExtension hG))

/-- The twisting condition in the form `σ(ψ(σ⁻¹ g)) = ψ(z(w) g z(w)⁻¹)`. -/
theorem twist_apply (t : RigidInnerTwist W G z) (w : W.carrier)
    (g : G.affinePoints (CommAlgCat.of F K)) :
    W.proj w • isoPoints t.iso ((W.proj w)⁻¹ • g) =
      isoPoints t.iso (t.cocycle.val.val w * g * (t.cocycle.val.val w)⁻¹) := by
  rw [← t.twist w g, MulEquiv.apply_symm_apply]

/-- Isomorphic rigid inner twists have the same class. -/
theorem cohomologyClass_eq_of_isIsomorphic {t₁ t₂ : RigidInnerTwist W G z}
    (h : t₁.IsIsomorphic t₂) : t₁.cohomologyClass = t₂.cohomologyClass := by
  obtain ⟨e⟩ := h
  refine Quotient.sound ⟨e.element⁻¹, fun w => ?_⟩
  rw [inv_inv]
  exact e.cocycle_eq w

/-- Rigid inner twists of a connected reductive group with the same class are isomorphic. -/
theorem isIsomorphic_of_cohomologyClass_eq [IsAlgClosed K] [Algebra.IsAlgebraic F K]
    (hG : IsConnectedReductive G) {t₁ t₂ : RigidInnerTwist W G z}
    (h : t₁.cohomologyClass = t₂.cohomologyClass) : t₁.IsIsomorphic t₂ := by
  obtain ⟨a, ha⟩ := Quotient.exact h
  have ha' : ∀ w, t₂.cocycle.val.val w = a⁻¹ * t₁.cocycle.val.val w * W.proj w • a := ha
  have h₁ := t₁.isConnectedReductive_target hG
  have h₂ := t₂.isConnectedReductive_target hG
  have := h₁.smooth
  have := h₁.isAffineHom
  have := h₂.smooth
  have := h₂.isAffineHom
  let φ := localConjComposite t₁.iso t₂.iso a⁻¹
  have hφ1 : ∀ x, isoPoints φ x =
      isoPoints t₂.iso (a⁻¹ * (isoPoints t₁.iso).symm x * a⁻¹⁻¹) := by
    intro x
    change t₂.iso.toFun (𝟙 _) ((𝟙 _ ≫ a⁻¹) * (t₁.iso.toFun (𝟙 _)).symm x * (𝟙 _ ≫ a⁻¹)⁻¹) = _
    rw [Category.id_comp]
    rfl
  have hequiv : ∀ (σ : K ≃ₐ[F] K) x, σ • isoPoints φ (σ⁻¹ • x) = isoPoints φ x := by
    intro σ x
    obtain ⟨w, rfl⟩ := W.surjective_proj σ
    rw [hφ1, hφ1]
    have hx := t₁.twist w (W.proj w • (isoPoints t₁.iso).symm ((W.proj w)⁻¹ • x))
    rw [inv_smul_smul, MulEquiv.apply_symm_apply, smul_inv_smul] at hx
    rw [← inv_smul_smul (W.proj w) (a⁻¹ * (isoPoints t₁.iso).symm ((W.proj w)⁻¹ • x) * a⁻¹⁻¹),
      t₂.twist_apply w, hx, ha' w]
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
    have hb : (LocalGroupIso.ofIso e (pointTest F K)).toBaseChangeIso = φ.toBaseChangeIso := by
      rw [localGroupIso_ofIso_toBaseChangeIso]
      apply Iso.ext
      exact Descent.GaloisHom.baseChange_iso_hom f hf
    calc φ = LocalGroupIso.ofBaseChangeIso φ.toBaseChangeIso :=
          (LocalGroupIso.ofBaseChangeIso_toBaseChangeIso φ).symm
      _ = LocalGroupIso.ofBaseChangeIso (LocalGroupIso.ofIso e (pointTest F K)).toBaseChangeIso := by
          rw [hb]
      _ = _ := LocalGroupIso.ofBaseChangeIso_toBaseChangeIso _
  refine ⟨⟨e, a⁻¹, fun w => by rw [inv_inv]; exact ha' w, fun x => ?_⟩⟩
  have hx := hφ1 (isoPoints t₁.iso x)
  rw [MulEquiv.symm_apply_apply, he] at hx
  exact hx.symm

end RigidInnerTwist

namespace RigidInnerTwist

/-- Two rigid inner twists of a connected reductive group over a field of characteristic zero
are isomorphic exactly when their cocycles have the same class in `H¹(u → W, Z → G)`. -/
theorem isIsomorphic_iff_cohomologyClass_eq {F K : Type u} [Field F] [Field K] [Algebra F K]
    [CharZero F] [IsSepClosure F K] {W : UExtension F K}
    {G Z : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ G} (hG : IsConnectedReductive G)
    (t₁ t₂ : RigidInnerTwist W G z) :
    t₁.IsIsomorphic t₂ ↔ t₁.cohomologyClass = t₂.cohomologyClass := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : IsAlgClosed K := IsSepClosed.isAlgClosed_of_perfectField K
  have : Algebra.IsAlgebraic F K := inferInstance
  exact ⟨cohomologyClass_eq_of_isIsomorphic, isIsomorphic_of_cohomologyClass_eq hG⟩

end RigidInnerTwist

end Langlands.Endoscopy.Rigid
