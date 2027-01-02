import Langlands.Stabilization.Descent.PGL2Indices
import Langlands.Stabilization.Descent.PGL2InvolutionProof
import Langlands.Stabilization.Descent.DescentRationalXiProof
import Langlands.Stabilization.Descent.DescentNeutralProof
import Langlands.Endoscopy.SimultaneousTransfer.SchemeCentralizer

/-! # Component indices and the rational fibre at the projective involution -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open Global GroupScheme GeometricCoefficients TwistedElliptic
open GroupScheme.GaloisPointComparison TwistedElliptic.StableIndexCount
open Endoscopy.SimultaneousTransfer Matrix

namespace PGL2Involution

set_option maxHeartbeats 600000

local notation "K" => AlgebraicClosure ℚ
local notation "coeffAlg" => CommAlgCat.of ℚ
local notation "E" => GeneralLinear.affinePointsEquiv (Fin 2) (CommRingCat.of ℚ)

variable {G : OverQ} {q : GLscheme ⟶ G}

section Coordinates

variable {k L : Type} [Field k] [Field L] [Algebra ℚ k] [Algebra ℚ L]
  {e : G.affinePoints (coeffAlg k) ≃* PGL2 k}
  (he : ∀ x : GLscheme.affinePoints (coeffAlg k),
    e (GLscheme.affinePointsTarget q (coeffAlg k) x) = ProjGenLinGroup.mk (E (coeffAlg k) x))

include he

private theorem lift_point (y : G.affinePoints (coeffAlg k)) :
    ∃ x, GLscheme.affinePointsTarget q (coeffAlg k) x = y := by
  obtain ⟨g, hg⟩ := ProjGenLinGroup.mk_surjective (e y)
  refine ⟨(E (coeffAlg k)).symm g, e.injective ?_⟩
  rw [he, MulEquiv.apply_symm_apply, hg]

omit he in
private theorem lift_map (f : k →ₐ[ℚ] L) (y : GLscheme.affinePoints (coeffAlg k)) :
    ProjGenLinGroup.mk (E (coeffAlg L) (GLscheme.affinePointMap (CommAlgCat.ofHom f) y)) =
      ProjGenLinGroup.map f.toRingHom (ProjGenLinGroup.mk (E (coeffAlg k) y)) := by
  let u : coeffAlg k ⟶ coeffAlg L := CommAlgCat.ofHom f
  have hy := GeneralLinear.affinePointsEquiv_naturality (n := Fin 2)
    (R := CommRingCat.of ℚ) (S := coeffAlg k) (T := coeffAlg L) u y
  exact (congrArg (fun a : GL2 L => ProjGenLinGroup.mk a) hy).trans
    (ProjGenLinGroup.map_mk f.toRingHom (E (coeffAlg k) y)).symm

/-- The prescribed formula on lifts forces compatibility with every coefficient map. -/
private theorem coord_map {d : G.affinePoints (coeffAlg L) ≃* PGL2 L}
    (hd : ∀ x : GLscheme.affinePoints (coeffAlg L),
      d (GLscheme.affinePointsTarget q (coeffAlg L) x) = ProjGenLinGroup.mk (E (coeffAlg L) x))
    (f : k →ₐ[ℚ] L) (x : G.affinePoints (coeffAlg k)) :
    d (G.affinePointMap (CommAlgCat.ofHom f) x) = ProjGenLinGroup.map f.toRingHom (e x) := by
  obtain ⟨y, rfl⟩ := lift_point he x
  let u : coeffAlg k ⟶ coeffAlg L := CommAlgCat.ofHom f
  have hn : G.affinePointMap u (GLscheme.affinePointsTarget q (coeffAlg k) y) =
      GLscheme.affinePointsTarget q (coeffAlg L) (GLscheme.affinePointMap u y) :=
    DFunLike.congr_fun (GLscheme.affinePointsTarget_naturality q u) y
  exact (congrArg d hn).trans ((hd _).trans ((lift_map f y).trans
    (congrArg (ProjGenLinGroup.map f.toRingHom) (he y).symm)))

private theorem coord_neutral (hG : IsConnectedReductive G) (ht : Preimage q (neutralι q hG))
    (x : G.affinePoints (coeffAlg k)) :
    x ∈ ((identityComponent (central q hG).group).affinePointsTarget (neutralι q hG) (coeffAlg k)).range ↔
      e x ∈ torus k := by
  obtain ⟨y, rfl⟩ := lift_point he x
  rw [he, mk_mem_torus]
  exact ht k y

end Coordinates

section Chart

variable {e : G.affinePoints (coeffAlg ℚ) ≃* PGL2 ℚ} {d : Geom G ≃* PGL2 K}
  (he : ∀ x : GLscheme.affinePoints (coeffAlg ℚ),
    e (GLscheme.affinePointsTarget q (coeffAlg ℚ) x) = ProjGenLinGroup.mk (E (coeffAlg ℚ) x))
  (hd : ∀ x : GLscheme.affinePoints (coeffAlg K),
    d (GLscheme.affinePointsTarget q (coeffAlg K) x) = ProjGenLinGroup.mk (E (coeffAlg K) x))

local notation "r" => MulEquiv.trans (rationalCoeffEquiv ℚ G) e

include he in
private theorem coord_point : r (point q) = epsilon ℚ := by
  unfold point
  rw [MulEquiv.trans_apply, rationalCoeffEquiv_map, MulEquiv.apply_symm_apply, he,
    MulEquiv.apply_symm_apply]
  rfl

include he hd in
private theorem coord_extend (x : rationalPoints G) :
    d (geometricPoint x) = ProjGenLinGroup.map (algebraMap ℚ K) (r x) :=
  coord_map he hd (Algebra.ofId ℚ K) (rationalCoeffEquiv ℚ G x)

include he hd in
private theorem coord_geom_point : d (geometricPoint (point q)) = epsilon K := by
  rw [coord_extend he hd, coord_point he, epsilon, ProjGenLinGroup.map_mk]
  apply congrArg ProjGenLinGroup.mk
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [GeneralLinearGroup.map_apply, show (M ℚ).val = !![0, -1; 1, 0] from rfl,
      show (M K).val = !![0, -1; 1, 0] from rfl]

include hd in
private theorem coord_smul (σ : Gal ℚ) (x : Geom G) :
    d (σ • x) = ProjGenLinGroup.map σ.toRingEquiv.toRingHom (d x) :=
  coord_map hd hd σ.toAlgHom x

end Chart

private theorem conj_refl (a x : rationalPoints G) :
    (rationalTwist (Iso.refl G)).conj x a = x⁻¹ * a * x := by
  change x⁻¹ * a * (x ≫ (Iso.refl G).hom.hom.hom) = _
  rw [Iso.refl_hom, Grp.id_hom_hom, Category.comp_id]

private theorem endpoint_refl (a : rationalPoints G) (x : Geom G) :
    endpoint (Iso.refl G) a x = x⁻¹ * geometricPoint a * x := by
  change x⁻¹ * geometricPoint a * (x ≫ (Iso.refl G).hom.hom.hom) = _
  rw [Iso.refl_hom, Grp.id_hom_hom, Category.comp_id]

private theorem mem_range_coeff {H : OverQ} (i : H ⟶ G) (x : rationalPoints G) :
    x ∈ (rationalPoints.map i).range ↔
      rationalCoeffEquiv ℚ G x ∈ (H.affinePointsTarget i (coeffAlg ℚ)).range := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (rationalCoeffEquiv_map ℚ i y).symm⟩
  · rintro ⟨y, hy⟩
    obtain ⟨b, rfl⟩ := (rationalCoeffEquiv ℚ H).surjective y
    exact ⟨b, (rationalCoeffEquiv ℚ G).injective ((rationalCoeffEquiv_map ℚ i b).trans hy)⟩

private theorem chart_full {k : Type} [Field k] {H : Type*} [Group H] (e : H ≃* PGL2 k)
    {p : H} (hp : e p = epsilon k) (x : H) : x⁻¹ * p * x = p ↔ e x ∈ full k := by
  rw [← e.injective.eq_iff, map_mul, map_mul, map_inv, hp, full,
    Subgroup.mem_centralizer_singleton_iff, mul_assoc, inv_mul_eq_iff_eq_mul, eq_comm]

private theorem two (hi : PGL2InvolutionStatement) (k : Type) [Field k] [CharZero k] :
    (torus k).relIndex (full k) = 2 := (hi k).2.2.2.2.2.2.1

/-- In coefficient coordinates the rational neutral subgroup is the torus,
and the rational chart stabilizer is the entire projective centralizer. -/
private theorem rational_order (hi : PGL2InvolutionStatement) (hG : IsConnectedReductive G)
    (ht : Preimage q (neutralι q hG)) (hc : Coordinates q ℚ) :
    let Z := central q hG
    Nat.card (QuotientIntegration.LeftQuotient ((neutralPoints Z.hom).subgroupOf
      ((rationalTwist (Iso.refl G)).centralizer (point q)))) = 2 := by
  intro Z
  obtain ⟨e, he⟩ := hc
  let f := ((rationalCoeffEquiv ℚ G).trans e).toMonoidHom
  have hf : Function.Surjective f := ((rationalCoeffEquiv ℚ G).trans e).surjective
  have hn : neutralPoints Z.hom = (torus ℚ).comap f := by
    apply Subgroup.ext
    intro x
    exact (mem_range_coeff (neutralι q hG) x).trans (coord_neutral he hG ht _)
  have hz : (rationalTwist (Iso.refl G)).centralizer (point q) = (full ℚ).comap f := by
    apply Subgroup.ext
    intro x
    change (rationalTwist (Iso.refl G)).conj x (point q) = point q ↔ _
    rw [conj_refl]
    exact chart_full _ (coord_point he) x
  rw [Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel _)]
  change (neutralPoints Z.hom).relIndex _ = 2
  rw [hn, hz, Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective hf, two hi]

/-- The image of the geometric centralizer in projective coordinates is `full`.
The pullback of its torus is exactly the identity component. -/
private theorem geometric_order (hi : PGL2InvolutionStatement) (hG : IsConnectedReductive G)
    (ht : Preimage q (neutralι q hG)) (hc : Coordinates q ℚ) (hc' : Coordinates q K) :
    let Z := (central q hG).group
    Nat.card (Geom Z ⧸ (GaloisH1.onPoints (identityComponentι Z)).range) = 2 := by
  intro Z
  obtain ⟨e, he⟩ := hc
  obtain ⟨d, hd⟩ := hc'
  let j := GaloisH1.onPoints (central q hG).hom
  let f := d.toMonoidHom.comp j
  have hm (x : Geom G) : x ∈ j.range ↔ d x ∈ full K := by
    change x ∈ Centralizer.geomFull hG (Iso.refl G) (point q) ↔ _
    rw [mem_geomFull_iff, endpoint_refl]
    exact chart_full d (coord_geom_point he hd) x
  have hf : f.range = full K := by
    apply Subgroup.ext
    intro y
    obtain ⟨x, rfl⟩ := d.surjective y
    rw [← hm]
    exact ⟨fun ⟨z,h⟩ => ⟨z, d.injective h⟩, fun ⟨z,h⟩ => ⟨z, congrArg d h⟩⟩
  have hn : (GaloisH1.onPoints (identityComponentι Z)).range = (torus K).comap f := by
    apply Subgroup.ext
    intro x
    change _ ↔ d (j x) ∈ torus K
    rw [← coord_neutral hd hG ht]
    have hcomp (y : Geom (identityComponent Z)) : GaloisH1.onPoints (neutralι q hG) y =
        j (GaloisH1.onPoints (identityComponentι Z) y) := onPoints_comp _ _ y
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, hcomp y⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, full_injective hG (Iso.refl G) (point q) ((hcomp y).symm.trans hy)⟩
  change (GaloisH1.onPoints (identityComponentι Z)).range.index = 2
  rw [hn, Subgroup.index_comap, hf, two hi]

/-- The stable fixed cosets inject into the geometric components by choosing
representatives in the full centralizer and inverting them. -/
private theorem stable_bound (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G)
    (hg : Nat.card (Geom (Centralizer.full hG θ p).group ⧸
      (GaloisH1.onPoints (identityComponentι (Centralizer.full hG θ p).group)).range) = 2) :
    Centralizer.tildeIota hG θ p ≤ 2 := by
  let Z := (Centralizer.full hG θ p).group
  let H := (GaloisH1.onPoints (identityComponentι Z)).range
  have : Finite (Geom Z ⧸ H) := (Nat.card_pos_iff.mp (show 0 < Nat.card (Geom Z ⧸ H) by
    rw [hg]; decide)).2
  refine le_trans (Nat.card_le_card_of_injective (fun c : Centralizer.FixedComponents hG θ p =>
    (QuotientGroup.mk (fullRep hG θ p c)⁻¹ : Geom Z ⧸ H)) ?_) hg.le
  intro c b h
  have hm : fullRep hG θ p b * (fullRep hG θ p c)⁻¹ ∈ H := by
    simpa only [inv_inv] using (QuotientGroup.eq.mp h.symm)
  obtain ⟨y, hy⟩ := hm
  have hmem : GaloisH1.onPoints (identityComponentι Z ≫ (Centralizer.full hG θ p).hom) y ∈
      Centralizer.geomStable hG θ p :=
    Centralizer.neutral_le_stable hG θ p _ (SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩)
  rw [onPoints_comp, hy, map_mul, map_inv, fullRep_spec, fullRep_spec] at hmem
  apply fixed_ext
  rw [← rep_mk c, ← rep_mk b]
  exact mk_eq_of_rel hmem

/-- At zero in the one-parameter chart the field statement applies to `epsilon` itself. -/
private theorem stable_epsilon (hi : PGL2InvolutionStatement) (b : PGL2 ℚ) :
    Stable ℚ (epsilon ℚ) b ↔ IsConj (epsilon ℚ) b := by
  obtain ⟨h0, _, hs⟩ := (hi ℚ).2.2.2.2.2.2.2 0 (by norm_num)
  rw [← h0 rfl]
  exact hs b

/-- Apply the matrix calculation to a stable transporter for the actual point. -/
private theorem rational_conjugator (hi : PGL2InvolutionStatement) (hG : IsConnectedReductive G)
    (ht : Preimage q (neutralι q hG)) (hc : Coordinates q ℚ) (hc' : Coordinates q K)
    (hs : SubgroupFunctor.range (Centralizer.stableι hG (Iso.refl G) (point q)) =
      SubgroupFunctor.range (neutralι q hG)) (b : rationalPoints G)
    (hb : StablyConjugate hG (Iso.refl G) (point q) b) :
    ∃ g, (rationalTwist (Iso.refl G)).conj g (point q) = b := by
  obtain ⟨e, he⟩ := hc
  obtain ⟨d, hd⟩ := hc'
  let f := (rationalCoeffEquiv ℚ G).trans e
  obtain ⟨x, hx, hxσ⟩ := hb
  have hp : f (point q) = epsilon ℚ := coord_point he
  have h : Stable ℚ (epsilon ℚ) (f b) := by
    refine ⟨d x, ?_, ?_⟩
    · rw [endpoint_refl] at hx
      have hy := congrArg d hx
      rw [map_mul, map_mul, map_inv, coord_extend he hd, coord_point he, coord_extend he hd] at hy
      exact hy
    · intro σ
      have hσ := hxσ σ
      change x * (σ • x)⁻¹ ∈ (SubgroupFunctor.range
        (Centralizer.stableι hG (Iso.refl G) (point q))).carrier
          ((algSpec (CommRingCat.of ℚ)).obj (Opposite.op (coeffAlg K))) at hσ
      rw [hs] at hσ
      have hy := (coord_neutral hd hG ht (x * (σ • x)⁻¹)).mp hσ
      rw [map_mul, map_inv, coord_smul hd] at hy
      exact hy
  obtain ⟨z, hz⟩ := isConj_iff.mp ((stable_epsilon hi _).mp h)
  refine ⟨f.symm z⁻¹, f.injective ?_⟩
  rw [conj_refl, map_mul, map_mul, map_inv, f.apply_symm_apply, inv_inv, hp, hz]

private theorem stable_of_rational (hG : IsConnectedReductive G) (θ : G ≅ G)
    (a b : rationalPoints G) (h : ∃ g, (rationalTwist θ).conj g a = b) :
    StablyConjugate hG θ a b := by
  obtain ⟨g, rfl⟩ := h
  refine ⟨geometricPoint g, endpoint_geometricPoint θ a g, ?_⟩
  intro σ
  change geometricPoint g * (σ • geometricPoint g)⁻¹ ∈ _
  rw [geometricPoint_smul, mul_inv_cancel]
  exact Subgroup.one_mem _

private theorem indices (hi : PGL2InvolutionStatement) (hq : PGL2QuotientStatement)
    (hc : PGL2CentralizerStatement) (hG : IsConnectedReductive G) (θ : G ≅ G)
    (a : rationalPoints G) (hθ : θ = Iso.refl G) (hj : IsAdjointQuotient q) (ha : a = point q) :
    let Z := (Centralizer.full hG θ a).group
    Nat.card (IdentityComponent.RationalComponentQuotient Z) = 2 ∧
    Nat.card (Geom Z ⧸ (GaloisH1.onPoints (identityComponentι Z)).range) = 2 ∧
    Centralizer.iota hG θ a = 2 ∧ Centralizer.tildeIota hG θ a = 2 ∧
    ∀ b, StablyConjugate hG θ a b ↔ ∃ g, (rationalTwist θ).conj g a = b := by
  subst θ a
  intro Z
  obtain ⟨_, _, _, _, ht, i, hcomp⟩ := hc hi hq G q hG hj
  have hs : SubgroupFunctor.range (Centralizer.stableι hG (Iso.refl G) (point q)) =
      SubgroupFunctor.range (neutralι q hG) := by
    rw [← hcomp, SubgroupFunctor.range_iso_comp]
  have hr : Centralizer.stablePoints hG (Iso.refl G) (point q) = neutralPoints (central q hG).hom :=
    congrArg (fun S : SubgroupFunctor G => S.carrier (Over.mk (𝟙 (Spec (CommRingCat.of ℚ))))) hs
  have coord := (hq.2 G q hj).2.2
  have hn := rational_order hi hG ht (coord ℚ)
  have hg := geometric_order hi hG ht (coord ℚ) (coord K)
  have hu : Centralizer.iota hG (Iso.refl G) (point q) = 2 := by
    rw [Centralizer.iota, hr]
    exact hn
  obtain ⟨u⟩ := (schemeCentralizer G (Iso.refl G) (point q) Z (central q hG).hom
    (central q hG).represents).2.2
  refine ⟨(Nat.card_congr u.symm).trans hn, hg, hu, ?_, fun b =>
    ⟨rational_conjugator hi hG ht (coord ℚ) (coord K) hs b, stable_of_rational hG _ _ b⟩⟩
  refine le_antisymm (stable_bound hG _ _ hg) ?_
  obtain ⟨_, _, hj', he, _⟩ := stableIndexCount hG (Iso.refl G) (point q)
  rw [he, hu]
  exact Nat.le_mul_of_pos_right _ hj'

section Input

attribute [local instance] Input.fullGroupSmooth Input.fullGroupAffine

variable {V : Finset (Place ℚ)} {A : Input ℚ V} (a : A.Point)

/-- The order of the fixed subset is a positive multiple of the rational
order and at most the geometric order. -/
private theorem fixed_order (hr : Nat.card (DescentRationalXi.Rational (A := A) a) = 2)
    (hg : Nat.card (Geom (Input.fullGroup (A := A) a) ⧸ DescentXi.connected (A := A) a) = 2) :
    Nat.card (Input.FixedXi (A := A) a) = 2 ∧
      Nat.card (DescentRationalXi.Obstructions (A := A) a) = 1 := by
  let Z := Input.fullGroup (A := A) a
  let H := DescentXi.connected (A := A) a
  have : Finite (Geom Z ⧸ H) := (Nat.card_pos_iff.mp (show 0 < Nat.card (Geom Z ⧸ H) by
    rw [hg]; decide)).2
  let X := Input.FixedXi (A := A) a
  let inc : X → Geom Z ⧸ H := Subtype.val
  have hinj : Function.Injective inc := Subtype.val_injective
  have : Finite X := Finite.of_injective inc hinj
  have : Nonempty X := ⟨⟨QuotientGroup.mk (1 : Geom Z), by
    intro x hx σ
    have hm := QuotientGroup.eq.mp hx.symm
    rw [inv_one, one_mul] at hm
    obtain ⟨y, rfl⟩ := hm
    apply Eq.symm
    apply QuotientGroup.eq.mpr
    rw [inv_one, one_mul]
    exact ⟨_, GaloisH1.onPoints_smul (identityComponentι Z) σ y⟩⟩⟩
  have hpos : 0 < Nat.card X := Nat.card_pos
  have hle : Nat.card X ≤ 2 := (Nat.card_le_card_of_injective inc hinj).trans hg.le
  have hm := (descentRationalXi (A := A) a).2.1
  rw [hr] at hm
  change Nat.card X = 2 ∧ _
  change Nat.card X = _ at hm
  omega

private theorem conj_orbits {D T : Type*} [Group D] (B : Endoscopy.TwistedSpace D T)
    {x y : T} (h : ∃ g, B.conj g x = y) (z : T) :
    (∃ g, B.conj g y = z) ↔ ∃ g, B.conj g x = z := by
  obtain ⟨g, rfl⟩ := h
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨g * u, (B.conj_mul g u x).trans hu⟩
  · rintro ⟨u, hu⟩
    exact ⟨g⁻¹ * u, by rw [← B.conj_mul, mul_inv_cancel_left, hu]⟩

private theorem same_class (b : A.Point) (h : b ∈ A.globalOrbit a) :
    A.globalOrbit b = A.globalOrbit a :=
  Set.ext fun c => conj_orbits (rationalTwist A.X.twist) (x := a.val) (y := b.val) h c.val

private theorem fibre (ho : A.X.space.orbit a = A.globalOrbit a) (P : A.Parameters) :
    {C | P.label C = P.chi ⟨_, Set.mem_range_self a⟩} =
      ({⟨A.globalOrbit a, Set.mem_range_self a⟩} : Set A.GlobalClass) := by
  apply Set.ext
  intro C
  rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    obtain ⟨_, b, rfl⟩ := C
    have he := congrArg Subtype.val (P.chi.injective h)
    change (P.stableClass ⟨A.globalOrbit b, Set.mem_range_self b⟩).val = A.X.space.orbit a at he
    rw [P.stableClass_eq, ho] at he
    apply Subtype.ext
    apply same_class (A := A)
    rw [← he]
    exact (stableConjugacy A.X.group.reductive A.X.twist).1.refl b.val
  · rintro rfl
    exact congrArg P.chi (Subtype.ext (P.stableClass_eq a))

end Input
end PGL2Involution

open PGL2Involution

/-- All three component orders are two, while the stable parameter has a single
rational class and the component obstruction is trivial. -/
theorem pgl2Indices : PGL2IndicesStatement := by
  intro hi hq hc V A a h
  obtain ⟨hθ, q, hj, ha⟩ := h
  obtain ⟨hr, hg, hu, ht, hs⟩ := indices hi hq hc A.X.group.reductive A.X.twist a.val hθ hj ha
  obtain ⟨hf, hk⟩ := fixed_order (A := A) a hr hg
  have ho : A.X.space.orbit a = A.globalOrbit a := Set.ext fun b => hs b.val
  refine ⟨hr, hg, hf, hk, hu, ht, ?_, ho, fibre (A := A) a ho⟩
  intro htest
  have hone := (descentNeutral.{0}.1 (A := A) a).1.mpr htest
  exact absurd (hf.symm.trans hone) (by decide)

end Langlands.Stabilization.Descent
