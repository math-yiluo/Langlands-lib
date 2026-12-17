import Langlands.Ngo.DeltaCodimension.DiscFrames
import Langlands.Ngo.DeltaCodimension.FramedCover
import Langlands.Ngo.DeltaCodimension.ToralDiscProof
import Langlands.Ngo.Hitchin.DiscDominance
import Langlands.Ngo.Hitchin.SmoothCurveFormalDisc
import Langlands.Ngo.Local.LieDefectIndexProof
import Langlands.Ngo.ToralPolynomialityProof

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry.Picard
open CommRingCat (ofHom)

universe u v w z

namespace Langlands.Ngo.Hitchin

open DeltaCodimension
open scoped Langlands.Ngo.Local
attribute [local instance] finite_weylGroup

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}
  {ι : Type v} [Finite ι] {M : Type u} {N : Type z} [AddCommGroup M] [AddCommGroup N]
  [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
  {P : RootDatum ι M N} [P.IsReduced] (β : P.Base) (hc : GoodCharacteristic k β)
  {Θ : Type w} [Group Θ] {ρ : EtaleRightTorsor X.left Θ} {act : Θ →* P.Aut}
  {B : ToralTwist X.hom ρ act} {δ : ToralDilation k P} (E : B.Dilation δ)
  (H : B.Weyl) {R : Over X.left} (s : ρ.F.obj (op R))
  (F : DeckSections R H.group (weylAction act))
  (hs : ∀ Z : Over X.left, Function.Bijective fun f : Z ⟶ R => ρ.F.map f.op s)
  (hf : ∀ w : P.weylGroup, F.coord w = H.chart s (ConstantFinite.point R w))
  {D : LineBundle X.left} (σ : SchemeAction H.group (E.twistedSpace D))
  (hσ : ∀ (Z : Over X.left) (r : LineFrame D Z) (w : Z ⟶ H.group.X)
    (x : Z ⟶ E.twistedSpace D),
    let τ := scalarTwist (Dilation.ofGm E.spaceAction) D
    τ.chart r (σ.act w x) = H.action.act w (τ.chart r x))

include hc hs hf hσ

set_option maxHeartbeats 1200000 in
/-- A generically regular section over the extended disc admits an
equivariant cameral presentation with finite cameral algebra. -/
theorem existsCameralDisc {K : Type u} [Field K] [IsAlgClosed K]
    {t : Spec (.of K) ⟶ Spec (.of k)} (η : FormalDisc X t)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (φ : K →+* Ω)
    {t' : Spec (.of Ω) ⟶ Spec (.of k)} (h : Spec.map (ofHom φ) ≫ t = t')
    (b : Parameter X (E.twistedBase D) (Over.mk t'))
    (hreg : (η.extend φ h ≫ b.left) ⁻¹ᵁ E.twistedRegular D ≠ ⊥) :
    ∃ a : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω, a (rootDiscriminant Ω P) ≠ 0 ∧
      Module.Finite (PowerSeries Ω) (Local.cameralAlgebra a) ∧
      IsCameralDisc σ (E.twistedCover D) F (η.extend φ h ≫ b.left) a := by
  let := (Spec.preimage t).hom.toAlgebra
  have hcK : GoodCharacteristic K β := by
    unfold GoodCharacteristic at hc ⊢
    rwa [← Algebra.ringChar_eq k K]
  obtain ⟨G⟩ := toralPolynomiality K ι M N P β hcK
  obtain ⟨e⟩ := DiscCover.lineFrame η.toCurve D
  obtain ⟨s'⟩ := DiscCover.torsorFrame η.toCurve ρ
  obtain ⟨τ, hτ⟩ := toralDisc E η e s' G
  let := φ.toAlgebra
  let := (Spec.preimage t').hom.toAlgebra
  obtain ⟨a, -, ha⟩ := hτ φ h b
  let d := Spec.map (ofHom (PowerSeries.map φ)) ≫ η.toCurve
  let q := discPoint η φ h b
  let r := e.restrict (discMap η φ)
  let sΩ := ρ.F.map (discMap η φ).op s'
  have hne := DiscCover.discriminant_ne_zero E d r sΩ q a ha hreg
  have hcΩ : GoodCharacteristic Ω β := by
    unfold GoodCharacteristic at hc ⊢
    rwa [← Algebra.ringChar_eq k Ω]
  obtain ⟨hfin, -⟩ := Local.lieDefectIndex Ω ι M N P β hcΩ a hne
  obtain ⟨j, hj⟩ := (hs (Over.mk d)).surjective sΩ
  exact ⟨a, hne, hfin, DiscCover.framed_square E H σ hσ d r sΩ q a ha s F hf j hj⟩

set_option maxHeartbeats 1200000 in
/-- There is a cameral presentation on a formal disc centred at any
geometric point of a fibre of a generically regular family. -/
theorem existsCameralDisc_at [SmoothOfRelativeDimension 1 X.hom]
    [GeometricallyConnected X.hom] [Smooth X.hom] {U : Over (Spec (.of k))}
    (p : Parameter X (E.twistedBase D) U)
    (hp : genericallyRegular X (E.twistedRegular D) p = ⊤)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (b : Spec (.of Ω) ⟶ U.left)
    (x : Over.mk (b ≫ U.hom) ⟶ X) :
    let a₀ := (Over.pullback X.hom).map (Over.homMk b rfl : Over.mk (b ≫ U.hom) ⟶ U) ≫ p
    ∃ d : FormalDisc X (b ≫ U.hom), d.point = x.left ∧
      ∃ a : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω, a (rootDiscriminant Ω P) ≠ 0 ∧
        Module.Finite (PowerSeries Ω) (Local.cameralAlgebra a) ∧
        IsCameralDisc σ (E.twistedCover D) F
          (d.extend (RingHom.id Ω) spec_id_comp ≫ a₀.left) a := by
  intro a₀
  obtain ⟨d, hd⟩ := smoothCurveFormalDisc k X Ω (b ≫ U.hom) x.left (Over.w x)
  refine ⟨d, hd, existsCameralDisc β hc E H s F hs hf σ hσ d (RingHom.id Ω)
    spec_id_comp a₀ ?_⟩
  refine d.extend_preimage_ne_bot (RingHom.id Ω) spec_id_comp
    (regularOpen X (E.twistedRegular D) a₀) ?_
  let w : Spec (.of Ω) := IsLocalRing.closedPoint Ω
  have hw : w ∈ genericallyRegular X (E.twistedRegular D) a₀ := by
    unfold a₀
    rw [genericallyRegular_pullback, hp]
    trivial
  obtain ⟨y, hy, -⟩ := (mem_genericallyRegular X (E.twistedRegular D) a₀ w).mp hw
  exact ⟨y, hy⟩

end Langlands.Ngo.Hitchin
