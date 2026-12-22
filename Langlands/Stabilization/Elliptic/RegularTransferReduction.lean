import Langlands.Stabilization.Elliptic.RationalTransfer
import Langlands.Stabilization.Elliptic.RegularTransferUnique
import Langlands.Endoscopy.LocalDuality.MaximalTorusQuotientProof
import Langlands.GroupScheme.CocharacterTransportNaturality
import Langlands.GroupScheme.PointCentralizer
import Langlands.GroupScheme.InnerAutomorphism

/-! # Kottwitz §6.10(b) from rational transfer and descent -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Endoscopy.LocalDuality Multiplicative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
variable {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
local notation "K" => AlgebraicClosure F
local notation "TC" => CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))

section Dual

variable (M : DualModel F G L)

/-- The element `s` of an elliptic triple, as a matrix in the ambient dual group. -/
abbrev EllipticTriple.sDual (A : EllipticTriple F L) : ComplexGL L.n := A.D.s

/-- The central cocycle of an elliptic triple, with values in the ambient dual group. -/
abbrev EllipticTriple.cDual (A : EllipticTriple F L) (σ : Gal(AlgebraicClosure F/F)) :
    ComplexGL L.n := A.D.cocycle σ

/-- The element `s` lies in the dual group. -/
theorem EllipticTriple.s_mem_dual (A : EllipticTriple F L) : A.sDual ∈ L.dual := by
  have h := A.D.s_mem
  change A.D.s * 1⁻¹ ∈ L.dual at h
  simpa using h

/-- The element `s` commutes with the endoscopic dual group. -/
theorem EllipticTriple.s_comm_of_mem (A : EllipticTriple F L) {g : ComplexGL L.n}
    (hg : (g, (1 : Gal(AlgebraicClosure F/F))) ∈ A.D.group) :
    A.sDual * g = g * A.sDual := by
  have h : g ∈ {g : ComplexGL L.untwisted.n |
      MonoidHom.inl (ComplexGL L.untwisted.n) Gal(AlgebraicClosure F/F) g ∈ A.D.group} := hg
  rw [A.D.dual_eq] at h
  exact (connectedComponentIn_subset _ _ h).2

/-- An admissible `x` conjugates `s` into the dual torus. -/
theorem exists_embed_conj_s {A : EllipticTriple F L}
    {b : Choice F A.H} {a : Choice F G}
    {f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus} {x : ComplexGL L.n}
    (h : AdmissibleVia M A b a f x) :
    ∃ u : TorusDualPoints a, x * A.sDual * x⁻¹ = M.embed a u := by
  obtain ⟨hx, hadm⟩ := h
  have hs := A.s_mem_dual
  have hmem : x * A.sDual * x⁻¹ ∈
      L.dual ⊓ Subgroup.centralizer ((M.embed a).range : Set (ComplexGL L.n)) := by
    refine ⟨L.dual.mul_mem (L.dual.mul_mem hx hs) (L.dual.inv_mem hx),
      Subgroup.mem_centralizer_iff.mpr ?_⟩
    rintro _ ⟨z, rfl⟩
    have hz := hadm z
    simp only at hz
    rw [← hz]
    have hc := A.s_comm_of_mem ((A.model.isDual b).2.1 ⟨dualPullback b a f.hom z, rfl⟩)
    simp only [mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc _ A.sDual, ← mul_assoc A.sDual, hc]
  rw [(M.isDual a).2.2.2.1] at hmem
  obtain ⟨u, hu⟩ := hmem
  exact ⟨u, hu.symm⟩

end Dual

section Galois

omit [NumberField F] in
/-- The Galois action on cocharacters commutes with composition by a morphism
defined over `F`. -/
theorem cocharacter_galois_comp {T T' : CommGroupScheme (Spec (CommRingCat.of F))} (φ : T ⟶ T')
    (σ : Gal(AlgebraicClosure F/F))
    (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) :
    cocharacterLattice.galoisRepresentation F K T' σ
        (ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ) =
      cocharacterLattice.galoisRepresentation F K T σ ν ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ := by
  apply Additive.ofMul.injective
  change transportCocharacter (algebraBaseMap F K) (galoisBaseMap F K σ)
      (galoisBaseMap_over F K σ) T'.toGrp
      (CommGroupScheme.groupHom ν ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map (CommGroupScheme.groupHom φ)) = _
  exact transportCocharacter_naturality (algebraBaseMap F K) (galoisBaseMap F K σ)
    (galoisBaseMap_over F K σ) (CommGroupScheme.groupHom φ) (CommGroupScheme.groupHom ν)

omit [NumberField F] in
/-- The dual pullback by a morphism over `F` is Galois equivariant. -/
theorem dualPullback_galois {H : GroupScheme (Spec (CommRingCat.of F))}
    (b : Choice F H) (a : Choice F G) (φ : b.torus ⟶ a.torus) (σ : Gal(AlgebraicClosure F/F))
    (z : TorusDualPoints a) :
    dualPullback b a ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ)
        (z.comp (torusAction a σ).toAddMonoidHom.toMultiplicative) =
      (dualPullback b a ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ) z).comp
        (torusAction b σ).toAddMonoidHom.toMultiplicative := by
  refine MonoidHom.ext fun w => ?_
  change z (ofAdd (torusAction a σ
      (w.toAdd ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ))) =
    z (ofAdd (torusAction b σ w.toAdd ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ))
  rw [cocharacter_galois_comp]

end Galois

section Kappa

variable (M : DualModel F G L)

/-- A dual torus point whose image is central in the dual group is trivial on
the cocharacters of the simply connected torus. -/
theorem toScDual_eq_one_of_central (hG : IsConnectedReductive G) (a : Choice F G)
    {ζ : TorusDualPoints a} (hζ : ∀ y ∈ L.dual, M.embed a ζ * y = y * M.embed a ζ) :
    toScDual a ζ = 1 := by
  obtain ⟨-, -, -, -, ⟨h, J, _, P, hP, -, hcoroot⟩, -⟩ := M.isDual a
  have hspan := Choice.corootImage_eq_corootSpan hG a hP
  have hroot : ∀ i, ζ (ofAdd (P.coroot i)) = 1 := by
    intro i
    have hi : P.coroot i ∈ {x | IsDualRoot a L (M.embed a) x} := by
      rw [← hcoroot]; exact ⟨i, rfl⟩
    obtain ⟨-, u, hu, -, hmem, -, hconj⟩ := hi
    have h1 := hconj ζ 1
    rw [hζ _ (hmem 1), mul_inv_cancel_right, mul_one] at h1
    exact Units.ext (hu h1).symm
  refine MonoidHom.ext fun y => ?_
  change ζ (ofAdd (a.corootMap K y.toAdd)) = 1
  have hy : a.corootMap K y.toAdd ∈ P.corootSpan ℤ := by
    rw [← hspan]; exact ⟨y.toAdd, rfl⟩
  generalize a.corootMap K y.toAdd = v at hy ⊢
  induction hy using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hroot i
  | zero => simp
  | add x y _ _ hx hy => rw [ofAdd_add, map_mul, hx, hy, one_mul]
  | smul n x _ hx => rw [ofAdd_zsmul, map_zpow, hx, one_zpow]

omit [NumberField F] in
/-- A central element of the dual group lies in every dual torus. -/
theorem center_mem_range (a : Choice F G) {z : ComplexGL L.n}
    (hz : z ∈ Endoscopy.Data.center L) : ∃ ζ, M.embed a ζ = z := by
  have hmem : z ∈ L.dual ⊓ Subgroup.centralizer ((M.embed a).range : Set (ComplexGL L.n)) := by
    refine ⟨hz.1, Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro y hy
    exact (Subgroup.mem_centralizer_iff.mp hz.2 y ((M.isDual a).2.1 hy))
  rw [(M.isDual a).2.2.2.1] at hmem
  exact hmem

/-- Over `σ`, the image of `s` in the dual torus is moved by the cocycle. -/
theorem embed_galois_conj_s {A : EllipticTriple F L} {b : Choice F A.H} {a : Choice F G}
    (φ : b.torus ≅ a.torus) {x : ComplexGL L.n}
    (hx : AdmissibleVia M A b a ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso φ) x)
    {u : TorusDualPoints a} (hu : x * A.sDual * x⁻¹ = M.embed a u)
    (σ : Gal(AlgebraicClosure F/F)) :
    M.embed a (u.comp (torusAction a σ⁻¹).toAddMonoidHom.toMultiplicative) =
      (A.cDual σ)⁻¹ * M.embed a u := by
  have hadm : ∀ z, x * A.model.embed b (dualPullback b a
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom) z) * x⁻¹ = M.embed a z :=
    fun z => hx.2 z
  obtain ⟨g, hg, hgj⟩ := (M.isDual a).2.2.2.2.2 σ
  obtain ⟨h, hh, hhj⟩ := (A.model.isDual b).2.2.2.2.2 σ
  have hhD : (h, σ) ∈ A.D.group := hh
  set k := x * h * x⁻¹ with hk_def
  have hk : ∀ z, k * M.embed a z * k⁻¹ = g * M.embed a z * g⁻¹ := by
    intro z
    rw [hgj z, ← hadm (z.comp _), dualPullback_galois, ← hhj, ← hadm z, hk_def]
    group
  have hx1 : (x, (1 : Gal(AlgebraicClosure F/F))) ∈ L.group := hx.1
  have hmL : g⁻¹ * k ∈ L.dual := by
    have hmem := L.group.mul_mem (L.group.inv_mem hg)
      (L.group.mul_mem (L.group.mul_mem hx1 (A.D.le hhD)) (L.group.inv_mem hx1))
    change (g⁻¹ * k, (1 : Gal(AlgebraicClosure F/F))) ∈ L.group
    convert hmem using 1
    ext
    · simp [hk_def, mul_assoc]
    · simp
  have hm : g⁻¹ * k ∈
      L.dual ⊓ Subgroup.centralizer ((M.embed a).range : Set (ComplexGL L.n)) := by
    refine ⟨hmL, Subgroup.mem_centralizer_iff.mpr ?_⟩
    rintro _ ⟨z, rfl⟩
    have := hk z
    calc M.embed a z * (g⁻¹ * k) = g⁻¹ * (g * M.embed a z * g⁻¹) * k := by group
      _ = g⁻¹ * (k * M.embed a z * k⁻¹) * k := by rw [this]
      _ = g⁻¹ * k * M.embed a z := by group
  rw [(M.isDual a).2.2.2.1] at hm
  obtain ⟨μ, hμ⟩ := hm
  have hkμ : k = g * M.embed a μ := by rw [hμ]; group
  have hconj := A.D.conj _ hhD
  have hsh : A.sDual * h * A.sDual⁻¹ = A.cDual σ * h := by
    have := congrArg Prod.fst hconj
    simpa using this
  have hhs : h * A.sDual * h⁻¹ = (A.cDual σ)⁻¹ * A.sDual := by
    have : h * A.sDual * h⁻¹ * A.sDual⁻¹ = (A.cDual σ)⁻¹ := by
      have h2 : A.sDual * h⁻¹ * A.sDual⁻¹ = h⁻¹ * (A.cDual σ)⁻¹ := by
        have := congrArg (·⁻¹) hsh
        simpa [mul_assoc] using this
      calc h * A.sDual * h⁻¹ * A.sDual⁻¹ = h * (A.sDual * h⁻¹ * A.sDual⁻¹) := by group
        _ = (A.cDual σ)⁻¹ := by rw [h2]; group
    calc h * A.sDual * h⁻¹ = h * A.sDual * h⁻¹ * A.sDual⁻¹ * A.sDual := by group
      _ = (A.cDual σ)⁻¹ * A.sDual := by rw [this]
  have hcen : A.cDual σ ∈ Endoscopy.Data.center L := A.D.isCocycle.2.1 σ
  have hxc : x * (A.cDual σ)⁻¹ = (A.cDual σ)⁻¹ * x :=
    (Subgroup.mem_centralizer_iff.mp
      ((Subgroup.centralizer _).inv_mem hcen.2) x hx.1)
  calc M.embed a (u.comp (torusAction a σ⁻¹).toAddMonoidHom.toMultiplicative)
      = g * M.embed a u * g⁻¹ := (hgj u).symm
    _ = g * M.embed a μ * M.embed a u * (M.embed a μ)⁻¹ * g⁻¹ := by
        have hcomm : M.embed a μ * M.embed a u = M.embed a u * M.embed a μ := by
          rw [← map_mul, ← map_mul]
          exact congrArg _ (mul_comm μ u)
        rw [mul_assoc g (M.embed a μ), hcomm]; group
    _ = k * M.embed a u * k⁻¹ := by rw [hkμ]; group
    _ = x * (h * A.sDual * h⁻¹) * x⁻¹ := by rw [← hu, hk_def]; group
    _ = (A.cDual σ)⁻¹ * M.embed a u := by
        rw [hhs, ← hu, ← mul_assoc, ← mul_assoc, hxc]; group

/-- The restriction of the image of `s` to the simply connected torus is Galois fixed. -/
theorem toScDual_mem_fixedDual (hG : IsConnectedReductive G) {A : EllipticTriple F L}
    {a : Choice F G} {u : TorusDualPoints a}
    (hgal : ∀ σ, M.embed a (u.comp (torusAction a σ⁻¹).toAddMonoidHom.toMultiplicative) =
      (A.cDual σ)⁻¹ * M.embed a u) :
    toScDual a u ∈ fixedDual (scAction a) := by
  intro σ y
  have hcen : (A.cDual σ⁻¹)⁻¹ ∈ Endoscopy.Data.center L :=
    (Endoscopy.Data.center L).inv_mem (A.D.isCocycle.2.1 σ⁻¹)
  have hσ := hgal σ⁻¹
  rw [inv_inv] at hσ
  have h1 : toScDual a
      (u.comp (torusAction a σ).toAddMonoidHom.toMultiplicative * u⁻¹) = 1 := by
    apply toScDual_eq_one_of_central M hG a
    intro w hw
    rw [map_mul, show M.embed a u⁻¹ = (M.embed a u)⁻¹ from map_inv (M.embed a) u, hσ,
      mul_inv_cancel_right]
    exact (Subgroup.mem_centralizer_iff.mp hcen.2 w hw).symm
  rw [map_mul, show toScDual a u⁻¹ = (toScDual a u)⁻¹ from map_inv (toScDual a) u] at h1
  have h2 : toScDual a (u.comp (torusAction a σ).toAddMonoidHom.toMultiplicative) =
      toScDual a u := mul_inv_eq_one.mp h1
  have h3 := DFunLike.congr_fun h2 (ofAdd y)
  change u (ofAdd (a.corootMap K (scAction a σ y))) = u (ofAdd (a.corootMap K y))
  rw [← a.corootMap_galois]
  exact h3

/-- Local triviality of the cocycle lifts the restriction of `s` to a fixed point
of the decomposition group. -/
theorem toScDual_mem_liftableAt (hG : IsConnectedReductive G) {A : EllipticTriple F L}
    {a : Choice F G} {u : TorusDualPoints a}
    (hgal : ∀ σ, M.embed a (u.comp (torusAction a σ⁻¹).toAddMonoidHom.toMultiplicative) =
      (A.cDual σ)⁻¹ * M.embed a u)
    (hfix : toScDual a u ∈ fixedDual (scAction a))
    {Δ : Type} [Group Δ] (d : Δ →* Gal(AlgebraicClosure F/F))
    (hloc : IsLocallyTrivialAt L A.D.cocycle d) :
    (⟨toScDual a u, hfix⟩ : fixedDual (scAction a)) ∈ liftableAt a d := by
  obtain ⟨z0, hz0, hz0c⟩ := hloc
  obtain ⟨ζ, hζ⟩ := center_mem_range M a hz0
  have hEu : M.embed a u ∈ L.dual := (M.isDual a).2.1 ⟨u, rfl⟩
  have key : ∀ τ : Δ,
      (u * ζ).comp (torusAction a (d τ)).toAddMonoidHom.toMultiplicative = u * ζ := by
    intro τ
    apply (M.isDual a).1
    obtain ⟨g, hg, hgj⟩ := (M.isDual a).2.2.2.2.2 (d τ)⁻¹
    have hd : d τ⁻¹ = (d τ)⁻¹ := map_inv d τ
    have hz := hz0c τ⁻¹ g (by rw [hd]; exact hg)
    rw [hd] at hz
    have hgz : g * z0 * g⁻¹ = z0 * A.cDual (d τ)⁻¹ := by
      rw [← hz, mul_inv_cancel_right]
    have hgal' := hgal (d τ)⁻¹
    rw [inv_inv] at hgal' hgj
    rw [MonoidHom.mul_comp, map_mul, map_mul, hgal', ← hgj ζ, hζ, hgz]
    have hcomm := Subgroup.mem_centralizer_iff.mp (A.D.isCocycle.2.1 (d τ)⁻¹).2
      (M.embed a u * z0) (L.dual.mul_mem hEu hz0.1)
    calc (A.cDual (d τ)⁻¹)⁻¹ * M.embed a u * (z0 * A.cDual (d τ)⁻¹)
        = (A.cDual (d τ)⁻¹)⁻¹ * (M.embed a u * z0 * A.cDual (d τ)⁻¹) := by group
      _ = (A.cDual (d τ)⁻¹)⁻¹ * (A.cDual (d τ)⁻¹ * (M.embed a u * z0)) := by rw [hcomm]
      _ = M.embed a u * z0 := by group
  refine ⟨u * ζ, fun τ y => DFunLike.congr_fun (key τ) (ofAdd y), ?_⟩
  have hζ1 : toScDual a ζ = 1 := by
    apply toScDual_eq_one_of_central M hG a
    intro w hw
    rw [hζ]
    exact (Subgroup.mem_centralizer_iff.mp hz0.2 w hw).symm
  rw [map_mul, hζ1]
  exact mul_one (toScDual a u)

/-- The restriction of the image of `s` lies in the Kottwitz group. -/
theorem mem_kottwitzGroup (hG : IsConnectedReductive G) {A : EllipticTriple F L}
    {a : Choice F G} {u : TorusDualPoints a}
    (hgal : ∀ σ, M.embed a (u.comp (torusAction a σ⁻¹).toAddMonoidHom.toMultiplicative) =
      (A.cDual σ)⁻¹ * M.embed a u)
    (hfix : toScDual a u ∈ fixedDual (scAction a)) :
    (⟨toScDual a u, hfix⟩ : fixedDual (scAction a)) ∈ kottwitzGroup a :=
  ⟨Subgroup.mem_iInf.mpr fun v => toScDual_mem_liftableAt M hG hgal hfix _ (A.finite_lift v),
    Subgroup.mem_iInf.mpr fun w => toScDual_mem_liftableAt M hG hgal hfix _ (A.real_lift w)⟩

end Kappa

section Existence

/-- Rational transfer and descent give a pair for every endoscopic class. -/
theorem exists_comesFrom (hS1 : RationalTransferExistenceStatement)
    (hS2 : StrongRepresentativeDescentStatement) (M : DualModel F G L) (hqs : IsQuasiSplit G)
    (hsc : ∀ a : Choice F G, IsSimplyConnected a.derived) (A : EllipticTriple F L)
    (z : EndoscopicClasses M A) : ∃ p, ComesFrom M A z p := by
  obtain ⟨r', f, x, hft, hadm⟩ := hS1 M hqs hsc A z.val.rep z.property
  let z' : StrongClass F G := ⟨r'.stable, r', rfl⟩
  have hc : r'.stable = z'.rep.stable := z'.property.choose_spec.symm
  obtain ⟨φ, g, hφt, hcmp⟩ := hS2 r' z'.rep hc
  obtain ⟨y, hy, hyj⟩ := (M.compare r'.a z'.rep.a
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso φ)).mp ⟨g, hcmp⟩
  have hadm' : AdmissibleVia M A z.val.rep.a z'.rep.a
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso (f ≪≫ φ)) (y⁻¹ * x) := by
    refine ⟨L.dual.mul_mem (L.dual.inv_mem hy) hadm.1, fun w => ?_⟩
    have h1 : x * A.model.embed z.val.rep.a (dualPullback z.val.rep.a r'.a
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f.hom)
        (dualPullback r'.a z'.rep.a
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom) w)) * x⁻¹ =
        M.embed r'.a (dualPullback r'.a z'.rep.a
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom) w) := hadm.2 _
    have h2 : y * M.embed z'.rep.a w * y⁻¹ = M.embed r'.a (dualPullback r'.a z'.rep.a
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom) w) := hyj w
    change y⁻¹ * x * A.model.embed z.val.rep.a (dualPullback z.val.rep.a z'.rep.a
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).map (f.hom ≫ φ.hom)) w) *
        (y⁻¹ * x)⁻¹ = M.embed z'.rep.a w
    rw [Functor.map_comp, ← dualPullback_comp _ r'.a]
    calc y⁻¹ * x * A.model.embed z.val.rep.a (dualPullback z.val.rep.a r'.a
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f.hom)
          (dualPullback r'.a z'.rep.a
            ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom) w)) * (y⁻¹ * x)⁻¹
        = y⁻¹ * (x * A.model.embed z.val.rep.a (dualPullback z.val.rep.a r'.a
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f.hom)
          (dualPullback r'.a z'.rep.a
            ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom) w)) * x⁻¹) * y := by
          group
      _ = M.embed z'.rep.a w := by rw [h1, ← h2]; group
  obtain ⟨u, hu⟩ := exists_embed_conj_s M hadm'
  have hgal := embed_galois_conj_s M (f ≪≫ φ) hadm' hu
  have hG := hqs.isConnectedReductive
  have hfix := toScDual_mem_fixedDual M hG hgal
  refine ⟨⟨z', ⟨⟨toScDual _ u, hfix⟩, mem_kottwitzGroup M hG hgal hfix⟩⟩,
    f ≪≫ φ, y⁻¹ * x, u, ?_, hadm', hu, rfl⟩
  rw [← hφt, ← hft, rationalPoints.map_apply, rationalPoints.map_apply,
    rationalPoints.map_apply, Category.assoc]
  rfl

end Existence

/-- `RegularTransferReductionStatement` holds: the rational transfer and the descent of
strong representatives give Kottwitz §6.10(b), with uniqueness from
`regularPairUniqueness`. -/
theorem regularTransferReduction : RegularTransferReductionStatement := by
  intro hS1 hS2 F _ _ G L M hqs hsc A z
  obtain ⟨p, hp⟩ := exists_comesFrom hS1 hS2 M hqs hsc A z
  exact ⟨p, hp, fun p' hp' => regularPairUniqueness M A z p' p hp' hp⟩

end Langlands.Stabilization.Elliptic
