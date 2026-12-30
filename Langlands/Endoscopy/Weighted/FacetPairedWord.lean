import Langlands.Endoscopy.Weighted.FacetPairedRankOne
import Langlands.Endoscopy.Weighted.FacetSubsystemTransportProof
import Langlands.Endoscopy.Weighted.FacetSplitAutomorphisms

/-! # Reduction of paired transporter words to torus and root lifts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart.OriginModel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois.Separable
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}
  {C : Chart R P} {E : Chart R Q} {Z : SplitChart R k}
  {O : C.OriginModel Z} {O' : E.OriginModel Z}

local notation "K" => SeparableClosure F
local notation "K'" => SeparableClosure L
local notation "Ω" => AlgebraicClosure k

/-- Generic geometric point of an integral section. -/
def genericSection (O : C.OriginModel Z) : O.model.integralSections →* GeometricLie.Points K C.G :=
  (sectionsEquiv C.G).symm.toMonoidHom.comp O.model.integralPointMap

theorem genericSection_injective (O : C.OriginModel Z) : Function.Injective O.genericSection :=
  (sectionsEquiv C.G).symm.injective.comp O.model.integralPointMap_injective

/-- Integrality of the full character lattice can be detected on the generic torus. -/
def ReadsTorus (O : C.OriginModel Z) : Prop :=
  ∀ (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) (d : O.model.integralSections),
    O.genericSection d = C.point h →
      ∀ χ, (Lie.characterValue (C.L.weight χ) h : K) ∈ sepClosureIntegers F

/-- All normalized lifts in restrictions have the indicated reductions. -/
def LiftsScaled (O : C.OriginModel Z) (f : R → GeometricLie.Points Ω Z.G) : Prop :=
  ∀ {S : Set D.I} {M : Chart S P} {h : S ⊆ R} {i : M.G ⟶ C.G}, C.Restricts M h i →
    ∀ {a : S} {n : GeometricLie.Points K M.G}, M.IsScaledLift a n →
      ∃ d, O.genericSection d = n ≫ i.hom.hom ∧ O.reduce d = f (Set.inclusion h a)

theorem ReadsTorus.partner (ht : O.ReadsTorus) (O' : E.OriginModel Z)
    {b : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    {b' : Lie.AffinePoints E.p.toSplitPinning.torus.toGrp K'} (hb : C.MatchedTorus E b b')
    {d : O.model.integralSections} (hd : O.genericSection d = C.point b) :
    ∃ d', O'.genericSection d' = E.point b' ∧ O'.reduce d' = O.reduce d := by
  have hx := ht b d hd
  obtain ⟨c, z, hc, hz, ec⟩ := O.torus b hx
  have hdc : d = c := O.genericSection_injective
    (hd.trans ((MulEquiv.symm_apply_eq (sectionsEquiv C.G)).mpr hc).symm)
  subst c
  have hz' (χ : D.X) : B'.ReducesTo (Lie.characterValue (E.L.weight χ) b' : K')
      (Lie.characterValue (Z.L.weight χ) z : Ω) := by
    obtain ⟨w, hw, hw'⟩ := (hb χ).reduces (hx χ)
    rw [show (Lie.characterValue (Z.L.weight χ) z : Ω) = w from
      (hz χ).choose_spec.symm.trans hw.choose_spec]
    exact hw'
  obtain ⟨d', z', hd', h', e'⟩ := O'.torus b' (fun χ => (hz' χ).choose)
  have he : z' = z := by
    apply Z.torus_ext
    exact fun χ => Units.ext ((h' χ).choose_spec.symm.trans (hz' χ).choose_spec)
  subst z'
  exact ⟨d', (MulEquiv.symm_apply_eq (sectionsEquiv E.G)).mpr hd', e'.trans ec.symm⟩

variable {M : Chart S P} {M' : Chart S Q} {h : S ⊆ R} {i : M.G ⟶ C.G} {j : M'.G ⟶ E.G}
  {f : R → GeometricLie.Points (AlgebraicClosure k) Z.G}
  (ho : O.LiftsScaled f) (ho' : O'.LiftsScaled f) (hi : C.Restricts M h i) (hj : E.Restricts M' h j)

include ho ho' hi hj in
/-- Starting at the right, move the torus past each letter and leave an integral
normalized word on the right. -/
theorem factor_word (l : List S) (n : S → GeometricLie.Points K M.G)
    (n' : S → GeometricLie.Points K' M'.G)
    (hn : ∀ a ∈ l, ∃ (v : Kˣ) (v' : K'ˣ), M.IsRootLift a v (n a) ∧ M'.IsRootLift a v' (n' a) ∧
      MatchedUnit P Q v v')
    {t : Lie.AffinePoints M.p.toSplitPinning.torus.toGrp K}
    {t' : Lie.AffinePoints M'.p.toSplitPinning.torus.toGrp K'} (ht : M.MatchedTorus M' t t') :
    ∃ (b : Lie.AffinePoints M.p.toSplitPinning.torus.toGrp K)
      (b' : Lie.AffinePoints M'.p.toSplitPinning.torus.toGrp K')
      (d : O.model.integralSections) (d' : O'.model.integralSections),
      M.MatchedTorus M' b b' ∧ O'.reduce d' = O.reduce d ∧
      ((l.map n).prod * M.point t) ≫ i.hom.hom = (M.point b ≫ i.hom.hom) * O.genericSection d ∧
      ((l.map n').prod * M'.point t') ≫ j.hom.hom = (M'.point b' ≫ j.hom.hom) * O'.genericSection d' := by
  induction l with
  | nil => exact ⟨t, t', 1, 1, ht, by simp, by simp, by simp⟩
  | cons a l ih =>
    obtain ⟨b, b', d, d', hb, hd, e, e'⟩ := ih (fun c hc => hn c (List.mem_cons_of_mem _ hc))
    obtain ⟨v, v', hv, hv', hpair⟩ := hn a (List.mem_cons_self ..)
    obtain ⟨m, hm, em⟩ := hv.factor b
    obtain ⟨m', hm', em'⟩ := hv'.factor b'
    obtain ⟨u, hu, eu⟩ := ho hi hm
    obtain ⟨u', hu', eu'⟩ := ho' hj hm'
    refine ⟨_, _, u * d, u' * d', hb.adjust a hpair, by rw [map_mul, map_mul, eu, eu', hd], ?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, mul_assoc, MonObj.mul_comp, e,
        ← mul_assoc, ← MonObj.mul_comp, em, MonObj.mul_comp, mul_assoc, map_mul, hu]
    · rw [List.map_cons, List.prod_cons, mul_assoc, MonObj.mul_comp, e',
        ← mul_assoc, ← MonObj.mul_comp, em', MonObj.mul_comp, mul_assoc, map_mul, hu']

private theorem collect_factors {g : GeometricLie.Points K M.G} {σ : Gal(K/F)}
    {s b t : Lie.AffinePoints M.p.toSplitPinning.torus.toGrp K}
    {J T V : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    {n : GeometricLie.Points K M.G} {d : O.model.integralSections}
    (hg : g⁻¹ * (σ • g) = M.point s * n)
    (ht : M.point t ≫ i.hom.hom = C.point T)
    (hb : M.point (s * b) ≫ i.hom.hom = C.point V)
    (he : (n * M.point t) ≫ i.hom.hom = (M.point b ≫ i.hom.hom) * O.genericSection d) :
    C.point J * ((g ≫ i.hom.hom)⁻¹ * (σ • (g ≫ i.hom.hom))) * C.point T =
      C.point (J * V) * O.genericSection d := by
  rw [← Restricts.galois_comp, ← GrpObj.inv_comp, ← MonObj.mul_comp, hg, ← ht,
    mul_assoc, ← MonObj.mul_comp, mul_assoc, MonObj.mul_comp, he, ← mul_assoc (M.point s ≫ _),
    ← MonObj.mul_comp, ← M.point_mul, hb, C.point_mul, mul_assoc]

include ho ho' hi hj in
/-- Matching of the two torus corrections and of the graded scalars of the
transporter suffices to match the entire corrected coboundary. -/
theorem partner_coboundary (ht : O.ReadsTorus)
    {g : GeometricLie.Points K M.G} {g' : GeometricLie.Points K' M'.G}
    (hg : M.PairedTransporters M' g g') {τ : TameOperator k} {σ : Gal(K/F)} {σ' : Gal(K'/L)}
    (hσ : τ.RealizedBy B σ) (hσ' : τ.RealizedBy B' σ')
    {J T : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    {J' T' : Lie.AffinePoints E.p.toSplitPinning.torus.toGrp K'}
    (hJ : C.MatchedTorus E J J') (hT : C.MatchedTorus E T T')
    {d : O.model.integralSections}
    (hd : O.genericSection d = C.point J * ((g ≫ i.hom.hom)⁻¹ * (σ • (g ≫ i.hom.hom))) * C.point T) :
    ∃ d', O'.genericSection d' = E.point J' * ((g' ≫ j.hom.hom)⁻¹ * (σ' • (g' ≫ j.hom.hom))) *
      E.point T' ∧ O'.reduce d' = O.reduce d := by
  obtain ⟨s, s', l, n, n', e, e', hn, hs⟩ := hg.2.2 τ σ σ' hσ hσ'
  obtain ⟨t, et, vt⟩ := hi.torus T
  obtain ⟨t', et', vt'⟩ := hj.torus T'
  have hpair : M.MatchedTorus M' t t' := by
    intro χ
    rw [vt, vt']
    exact hT χ
  obtain ⟨b, b', u, u', hb, hu, he, he'⟩ := factor_word ho ho' hi hj l n n' (by
    intro a ha
    obtain ⟨v, v', x, y, hx, hy, ex, ey, hxy⟩ := hn a ha
    exact ⟨v, v', hx, hy, x, y, ex, ey, hxy⟩) hpair
  obtain ⟨V, ev, vv⟩ := hi.exists_lift (s * b)
  obtain ⟨V', ev', vv'⟩ := hj.exists_lift (s' * b')
  have hv : C.MatchedTorus E V V' := by
    intro χ
    rw [← vv, ← vv']
    exact MatchedTorus.mul (show M.MatchedTorus M' s s' from hs) hb χ
  rw [collect_factors e et ev he] at hd
  have hu₀ : O.genericSection (d * u⁻¹) = C.point (J * V) := by
    rw [map_mul, map_inv, hd, mul_inv_cancel_right]
  obtain ⟨c', hc', hr⟩ := ht.partner O' (hJ.mul hv) hu₀
  refine ⟨c' * u', ?_, ?_⟩
  · rw [map_mul, hc', collect_factors e' et' ev' he']
  · rw [map_mul, hr, map_mul, map_inv, hu, inv_mul_cancel_right]

end Langlands.Endoscopy.Weighted.Facet.Chart.OriginModel
