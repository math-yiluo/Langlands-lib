import Langlands.Stabilization.Elliptic.InnerStrongRepresentative
import Langlands.Stabilization.Elliptic.InnerCentralizerTransportProof
import Langlands.Stabilization.Elliptic.RegularTransferUnique
import Langlands.Stabilization.Elliptic.TwistedTorusTransferProof
import Langlands.Stabilization.Singular.InnerFundamentalProof
import Langlands.Stabilization.Singular.GeometricTwistProof
import Langlands.Stabilization.TwistedElliptic.InnerFormCochain
import Langlands.GroupScheme.Torus.SplitSubtorusRetract

/-! # Rational strongly regular elliptic representatives in a quasi-split inner form -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Singular
open TwistedTorusTransferProof
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace InnerStrongRepresentative

variable {F : Type} [Field F] {G J : GroupScheme (Spec (CommRingCat.of F))}
local notation "K" => AlgebraicClosure F

/-- Inverting the identification replaces each inner conjugator `u` by `ψ⁻¹(u⁻¹)`. -/
private theorem exists_inverse (e : InnerIdentification J G) :
    ∃ d : InnerIdentification G J, d.ψ = e.ψ.symm := by
  refine ⟨⟨e.ψ.symm, ?_⟩, rfl⟩
  intro σ
  obtain ⟨u, hu⟩ := e.inner σ
  let φ := e.ψ.toFun (𝟙 _)
  refine ⟨φ.symm (u⁻¹), fun x => ?_⟩
  apply φ.injective
  change φ (Lie.affineMap J σ.toAlgHom (φ.symm x)) =
    φ (φ.symm (u⁻¹) * φ.symm (Lie.affineMap G σ.toAlgHom x) * (φ.symm (u⁻¹))⁻¹)
  have hx : Lie.affineMap G σ.toAlgHom (φ (φ.symm x)) =
      u * φ (Lie.affineMap J σ.toAlgHom (φ.symm x)) * u⁻¹ := hu (φ.symm x)
  rw [MulEquiv.apply_symm_apply] at hx
  simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, hx]
  group

variable [NumberField F]

set_option maxHeartbeats 600000 in
/-- The Galois translate of a matching is another matching, so the two differ by
conjugation in the target group. -/
private theorem comparison (e : InnerIdentification G J)
    (hG : IsConnectedReductive G) (hJ : IsConnectedReductive J)
    (a : Choice F G) (b : Choice F J)
    (t : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus)
    (ht : MatchesTori K a b e.ψ.toBaseChangeIso t) (σ : K ≃ₐ[F] K) :
    ∃ g, b.IsConjugationComparison K b g (t.symm ≪≫ GaloisConj.iso σ t) := by
  obtain ⟨s, hs, hsν⟩ := MatchesTori.exists_galois
    (GeometricTwist.isInnerGeometric hG hJ e) ht σ
  have he : s = GaloisConj.iso σ t := by
    apply Iso.ext
    apply (isSplitTorus_baseChange_of_isSepClosure (E := K) a.torus
      a.isMaximal.1).hom_ext_of_cocharacters_over_field
    intro ν
    let w := torusAction a σ⁻¹ ν
    have hw : cocharacterLattice.galoisRepresentation F K a.torus σ w = ν :=
      torusAction_apply_inv a σ ν
    have hν := (hsν w).symm.trans (GaloisConj.galoisRepresentation_comp σ t w)
    rw [hw] at hν
    exact hν
  rw [← he]
  exact ht.exists_isConjugationComparison hs

omit [NumberField F] in
/-- Evaluate the matching at the distinguished rational point of the torus. -/
private theorem point (e : InnerIdentification G J) (r : StrongRepresentative F G)
    (b : Choice F J)
    (t : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj r.a.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus)
    (ht : MatchesTori K r.a b e.ψ.toBaseChangeIso t) :
    IsConj (e.ψ.toFun (𝟙 _) (extendSection F G K r.element))
      (bcEquiv J (torusImage b t r.t)) := by
  obtain ⟨g, hg⟩ := (homConjugate_iff_points _ _).mp ht
  let x := baseChangeSectionHom (algebraBaseMap F K) G r.element
  have ha := hg _ (baseChangeSectionHom (algebraBaseMap F K) r.a.torus.toGrp r.t)
  simp only [Grp.comp_hom_hom, ← Category.assoc] at ha
  rw [← baseChangeSectionHom_naturality] at ha
  have hc : IsConj (bcEquiv J (x ≫ e.ψ.toBaseChangeIso.hom.hom.hom))
      (bcEquiv J (torusImage b t r.t)) := by
    refine isConj_iff.mpr ⟨bcEquiv J (_root_.Langlands.GroupScheme.constantPoint _ g _), ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul]
    exact congrArg (bcEquiv J) ha
  have hx : bcEquiv J (x ≫ e.ψ.toBaseChangeIso.hom.hom.hom) =
      e.ψ.toFun (𝟙 _) (extendSection F G K r.element) := by
    have hx' := TwistedElliptic.InnerFormCochain.geomIso_toBaseChangeIso e.ψ
      (TwistedElliptic.geomEquiv G x)
    change bcEquiv J ((bcEquiv G).symm (bcEquiv G x) ≫ e.ψ.toBaseChangeIso.hom.hom.hom) =
      e.ψ.toFun (𝟙 _) (bcEquiv G x) at hx'
    rw [MulEquiv.symm_apply_apply] at hx'
    rw [← baseChangeBasePointsEquiv_baseChangeSectionHom]
    exact hx'
  rw [← hx]
  exact hc

/-- Transfer the rational torus point to the quasi-split group up to geometric conjugacy. -/
private theorem rational (e : InnerIdentification G J) (hG : IsConnectedReductive G)
    (hq : IsQuasiSplit J) (hsc : ∀ b : Choice F J, IsSimplyConnected b.derived)
    (r : StrongRepresentative F G) :
    ∃ x : SectionPoints F J, IsConj (extendSection F J K x)
      (e.ψ.toFun (𝟙 _) (extendSection F G K r.element)) := by
  obtain ⟨b⟩ := nonempty_choice F J hq.isConnectedReductive
  obtain ⟨t, ht⟩ := exists_matchesTori (E := K) r.a b e.ψ.toBaseChangeIso
  obtain ⟨g, hg⟩ := exists_conj_extendSection hq hsc b r.a.torus r.a.isMaximal.1 t
    (comparison e hG hq.isConnectedReductive r.a b t ht)
  obtain ⟨x, hx⟩ := hg r.t
  exact ⟨x, ((point e r b t ht).trans (isConj_iff.mpr ⟨g, hx.symm⟩)).symm⟩

end InnerStrongRepresentative

/-- Rational transfer of the torus point, followed by centralizer transport
for the inverse inner identification. -/
theorem innerStrongRepresentativeExistence : InnerStrongRepresentativeExistenceStatement := by
  intro F _ _ J G e hq hG hsc r
  obtain ⟨d, hd⟩ := InnerStrongRepresentative.exists_inverse e
  obtain ⟨x, hx⟩ := InnerStrongRepresentative.rational d hG hq hsc r
  obtain ⟨y, hy, _⟩ := innerCentralizerTransport d hG hq.isConnectedReductive
    (nonempty_choice F J hq.isConnectedReductive) r x hx
  refine ⟨y, ?_⟩
  rw [hy]
  rw [hd] at hx
  let φ := e.ψ.toFun (𝟙 _)
  rw [← φ.apply_symm_apply (extendSection F G (AlgebraicClosure F) r.element)]
  exact φ.toMonoidHom.map_isConj hx

end Langlands.Stabilization.Elliptic
