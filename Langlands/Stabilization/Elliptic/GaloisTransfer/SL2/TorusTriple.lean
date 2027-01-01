import Langlands.Stabilization.Elliptic.GaloisTransfer.SL2.TransferCoefficient
import Langlands.Stabilization.Elliptic.GaloisTransfer.SL2.TransferReduction
import Langlands.Stabilization.Elliptic.GaloisTransfer.SL2.NeutralTransfer
import Langlands.Stabilization.Elliptic.SL2.DeterminantProof
import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransferReduction
import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransferUnique
import Langlands.Stabilization.Elliptic.GaloisTransfer.EndoscopicPairExistence
import Langlands.Stabilization.Elliptic.StrongRepresentativeDescent
import Langlands.Endoscopy.Data.SL2RootValue
import Langlands.GroupScheme.Reductive.SplitRankZeroIsomorphism
import Langlands.GroupScheme.SimplyConnected.SplitNecessityIndependentProof
import Langlands.GroupScheme.SimplyConnected.SimplyConnectedFieldExtensionProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof

/-! # The endoscopic torus triples of SL₂ -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.GaloisTransfer.SL2

open _root_.Langlands.Stabilization.Elliptic.SL2
  hiding NeutralTransfer TorusTransfer TransferIndex TransferStatement

open _root_.CategoryTheory _root_.AlgebraicGeometry
open Coefficient GroupScheme GroupScheme.AlgebraicFundamentalGroup Endoscopy.LocalDuality
open Endoscopy.Generic Endoscopy.Parameter Endoscopy.EllipticSL2 Multiplicative
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

namespace TorusTriple


/-! ### Dual roots of an endoscopic group -/

section Roots

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)}

local notation "K" => AlgebraicClosure F
local notation "TC" => CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))

/-- An admissible element carries a dual root of the endoscopic group to a dual root of
the ambient group, along the torus isomorphism. Since the root subgroup commutes with `s`,
the image of `s` in the ambient dual torus is trivial on the new root. -/
theorem isDualRoot_conj (M : DualModel F G L) (A : GaloisEllipticTriple F L)
    {b : Choice F A.H} {a : Choice F G} {f : (TC).obj b.torus ≅ (TC).obj a.torus}
    {y : ComplexGL L.n} (hadm : AdmissibleVia M A b a f y) {u₀ : TorusDualPoints a}
    (hs : y * A.sDual * y⁻¹ = M.embed a u₀) {x : b.lattice K}
    (hx : IsDualRoot b A.galoisL
      (A.model.embed b) x) :
    IsDualRoot a L (M.embed a) (x ≫ f.hom) ∧ ((u₀ (ofAdd (x ≫ f.hom)) : ℂ) = 1) := by
  obtain ⟨hx0, u, hinj, hadd, hmem, hpoly, hconj⟩ := hx
  rw [A.dual_eq] at hmem
  obtain ⟨hy, hyz⟩ := hadm
  let v : ℂ → ComplexGL L.n := fun r => y * u r * y⁻¹
  have hv : ∀ (z : TorusDualPoints a) r,
      M.embed a z * v r * (M.embed a z)⁻¹ = v ((z (ofAdd (x ≫ f.hom)) : ℂ) * r) := by
    intro z r
    have h1 : y * A.model.embed b (dualPullback b a f.hom z) * y⁻¹ = M.embed a z := hyz z
    have h2 := hconj (dualPullback b a f.hom z) r
    calc M.embed a z * v r * (M.embed a z)⁻¹
        = (y * A.model.embed b (dualPullback b a f.hom z) * y⁻¹) * (y * u r * y⁻¹) *
          (y * A.model.embed b (dualPullback b a f.hom z) * y⁻¹)⁻¹ := by rw [h1]
      _ = y * (A.model.embed b (dualPullback b a f.hom z) * u r *
          (A.model.embed b (dualPullback b a f.hom z))⁻¹) * y⁻¹ := by group
      _ = v ((z (ofAdd (x ≫ f.hom)) : ℂ) * r) := by rw [h2]; rfl
  have hvinj : Function.Injective v := by
    intro r r' h
    apply hinj
    have h' : y * u r * y⁻¹ = y * u r' * y⁻¹ := h
    simpa using h'
  have hroot : IsDualRoot a L (M.embed a) (x ≫ f.hom) := by
    refine ⟨fun h0 => hx0 ?_, v, hvinj, fun r s => ?_, fun r => ?_, ?_, hv⟩
    · calc x = (x ≫ f.hom) ≫ f.inv := by simp
        _ = 0 := by rw [h0, Limits.zero_comp]
    · change y * u (r + s) * y⁻¹ = (y * u r * y⁻¹) * (y * u s * y⁻¹)
      rw [hadd]
      group
    · exact L.dual.mul_mem (L.dual.mul_mem hy (A.D.le (hmem r))) (L.dual.inv_mem hy)
    · intro i k
      choose p hp using hpoly
      refine ⟨∑ l, ∑ j, Polynomial.C ((y : Matrix (Fin L.n) (Fin L.n) ℂ) i j) * p j l *
        Polynomial.C (((y⁻¹ : ComplexGL L.n) : Matrix (Fin L.n) (Fin L.n) ℂ) l k), fun r => ?_⟩
      simp only [v, Units.val_mul, Matrix.mul_apply, Finset.sum_mul, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, hp]
  refine ⟨hroot, ?_⟩
  have hc : ∀ r, A.sDual * u r = u r * A.sDual := fun r => A.s_comm_of_mem (hmem r)
  have hfix : M.embed a u₀ * v 1 * (M.embed a u₀)⁻¹ = v 1 := by
    rw [← hs]
    change (y * A.sDual * y⁻¹) * (y * u 1 * y⁻¹) * (y * A.sDual * y⁻¹)⁻¹ = y * u 1 * y⁻¹
    have h := hc 1
    calc (y * A.sDual * y⁻¹) * (y * u 1 * y⁻¹) * (y * A.sDual * y⁻¹)⁻¹
        = y * (A.sDual * u 1) * A.sDual⁻¹ * y⁻¹ := by group
      _ = y * u 1 * y⁻¹ := by rw [h]; group
  rw [hv] at hfix
  have := hvinj hfix
  simpa using this

/-- For a choice of `SL₂` whose torus is a norm-one torus, a nontrivial element of the
Kottwitz group is not trivial on any coroot: the coroot generates the cocharacters of the
simply connected torus, on which the element is the sign of the parity. -/
theorem value_ne_one_of_coroot (hsc : IsSimplyConnected (group F)) (d : F)
    [Fact (¬ IsSquare d)] (a : Choice F (group F))
    (ht : a.torus ≅ WeilGm.normOneCommGroupScheme (CommRingCat.of F) (Extension d))
    [IsIso a.scToTorus] (u₀ : TorusDualPoints a) (κ : kottwitzGroup a) (hκ : κ ≠ 1)
    (hu : toScDual a u₀ = κ.val.val) [IsAffineHom ((BC).obj (group F)).X.hom]
    {J : Type} [Finite J]
    (P : RootDatum J (characterLattice ((TC).obj a.torus)) (a.lattice K))
    (hP : IsRootDatumOf ((BC).map a.inclusion) P) (hred : P.IsReduced) (j : J) :
    ((u₀ (ofAdd (P.coroot j)) : ℂ) ≠ 1) := by
  obtain ⟨-, -, -, -, -, h6⟩ := normOne_kottwitzGroup F d a ht ‹_›
  obtain ⟨w, -, -, -, -, hpar⟩ := h6 (nonempty_extension_embeddings d).some
  have hcb := ComparisonProof.corootMap_bijective a
  let c : a.scLattice K ≃+ a.lattice K :=
    AddEquiv.ofBijective (a.corootMap K).toAddMonoidHom hcb
  have : Smooth (group F).X.hom := hsc.isSemisimple.isConnectedReductive.smooth
  have : IsAffineHom (group F).X.hom := hsc.isSemisimple.isConnectedReductive.isAffineHom
  have hi : IsMaximalTorus (T := (TC).obj a.torus) ((BC).map a.inclusion) :=
    (maximalTorusBaseChange F K (group F) a.torus a.inclusion a.isMaximal.1
      a.isMaximal.2.1).1 a.isMaximal
  have hspan : P.corootSpan ℤ = ⊤ :=
    splitSimplyConnectedCorootSpanIndependent K ((BC).obj (group F))
      (isSimplyConnectedFieldExtension F K (group F) hsc) ((TC).obj a.torus)
      (isSplitTorus_baseChange_of_isSepClosure (E := K) a.torus a.isMaximal.1)
      ((BC).map a.inclusion) hi J P hP hred
  have := hred
  obtain ⟨ν, hν⟩ := hcb.2 (P.coroot j)
  obtain ⟨ν₁, hν₁⟩ := w.surjective 1
  obtain ⟨n, hn⟩ := Endoscopy.Data.SL2EllipticTorus.coroot_generates_of_rankOne P
    (c.symm.trans w) hspan j (a.corootMap K ν₁)
  have h1 : w ν * n = 1 := by
    have hnν : n • ν = ν₁ := hcb.1 (by rw [map_zsmul, hν, hn])
    have hw : w (n • ν) = n • w ν := map_zsmul w.toAddMonoidHom n ν
    rw [← hν₁, ← hnν, hw, smul_eq_mul, mul_comm]
  have hodd : ¬ Even (w ν) := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h <;> rw [h] <;> decide
  intro h
  apply hodd
  rw [← hpar κ hκ ν, ← hu]
  change u₀ (ofAdd (a.corootMap K ν)) = 1
  rw [hν]
  exact Units.val_eq_one.mp h

/-- An admissible element conjugating `s` to a nontrivial element of the Kottwitz group of
a norm-one torus of `SL₂` leaves the endoscopic group without dual roots. -/
theorem not_isDualRoot (M : DualModel F (group F) L) (A : GaloisEllipticTriple F L)
    {b : Choice F A.H} {a : Choice F (group F)} {f : (TC).obj b.torus ≅ (TC).obj a.torus}
    {y : ComplexGL L.n} (hadm : AdmissibleVia M A b a f y) {u₀ : TorusDualPoints a}
    (hs : y * A.sDual * y⁻¹ = M.embed a u₀) (d : F) [Fact (¬ IsSquare d)]
    (ht : a.torus ≅ WeilGm.normOneCommGroupScheme (CommRingCat.of F) (Extension d))
    [IsIso a.scToTorus] (κ : kottwitzGroup a) (hκ : κ ≠ 1) (hu : toScDual a u₀ = κ.val.val)
    (x : b.lattice K) :
    ¬ IsDualRoot b A.galoisL
      (A.model.embed b) x := by
  intro hx
  obtain ⟨hroot, hval⟩ := isDualRoot_conj M A hadm hs hx
  obtain ⟨hG, J, _, P, hP, hred, hco⟩ := (M.isDual a).2.2.2.2.1
  have : IsAffineHom ((BC).obj (group F)).X.hom := hG.isAffineHom
  have hmem : x ≫ f.hom ∈ Set.range P.coroot := by rw [hco]; exact hroot
  obtain ⟨j, hj⟩ := hmem
  have hsc : IsSimplyConnected (group F) := (realization F).2.1
  apply value_ne_one_of_coroot hsc d a ht u₀ κ hκ hu P hP hred j
  rw [hj]
  exact hval

/-- A maximal torus of a quasi-split endoscopic group whose dual embedding has no dual
roots is the whole group: over the algebraic closure it is a split maximal torus without
roots, and isomorphisms descend along the field extension. -/
theorem isIso_inclusion_of_not_isDualRoot (A : GaloisEllipticTriple F L) (b : Choice F A.H)
    (hno : ∀ x, ¬ IsDualRoot b A.galoisL
      (A.model.embed b) x) :
    IsIso b.inclusion := by
  obtain ⟨hG, J, _, P, hP, -, hco⟩ := (A.model.isDual b).2.2.2.2.1
  have : IsAffineHom ((BC).obj A.H).X.hom := hG.isAffineHom
  have hJ : IsEmpty J := ⟨fun j => hno (P.coroot j) (by
    have h : P.coroot j ∈ Set.range P.coroot := ⟨j, rfl⟩
    rw [hco] at h
    exact h)⟩
  have hroot : roots (T := (TC).obj b.torus) ((BC).map b.inclusion) = ∅ := by
    rw [← hP.2.1]
    exact Set.range_eq_empty _
  have hH := A.quasiSplit.isConnectedReductive
  have : Smooth A.H.X.hom := hH.smooth
  have : IsAffineHom A.H.X.hom := hH.isAffineHom
  have hi : IsMaximalTorus (T := (TC).obj b.torus) ((BC).map b.inclusion) :=
    (maximalTorusBaseChange F K A.H b.torus b.inclusion b.isMaximal.1
      b.isMaximal.2.1).1 b.isMaximal
  have hT := isSplitTorus_baseChange_of_isSepClosure (E := K) b.torus b.isMaximal.1
  have : IsIso ((BC).map b.inclusion) := hG.isIso_of_roots_eq_empty hT hi hroot
  obtain ⟨hsurj, hflat, hqc⟩ := fieldExtension_fpqc F K
  have : Surjective (algebraBaseMap F K) := hsurj
  have : Flat (algebraBaseMap F K) := hflat
  have : QuasiCompact (algebraBaseMap F K) := hqc
  exact isIso_of_baseChange (algebraBaseMap F K) b.inclusion

end Roots

/-! ### Changing representatives -/

section Representatives

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)}

local notation "K" => AlgebraicClosure F
local notation "TC" => CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))

/-- The dual group of the L-group of a triple lies in the ambient dual group. -/
theorem mem_dual_of_mem (A : GaloisEllipticTriple F L) {g : ComplexGL L.n}
    (hg : g ∈ A.galoisL.dual) : g ∈ L.dual := by
  rw [A.dual_eq] at hg
  exact A.D.le hg

omit [NumberField F] in
/-- A rational torus isomorphism matching the two points carries the base-changed points. -/
theorem map_baseChange_point {H H' : GroupScheme (Spec (CommRingCat.of F))}
    (r : StrongRepresentative F H) (r' : StrongRepresentative F H') (φ : r'.a.torus ≅ r.a.torus)
    (hφ : rationalPoints.map (CommGroupScheme.groupHom φ.hom) r'.t = r.t) :
    rationalPoints.map (CommGroupScheme.groupHom ((TC).map φ.hom))
        (baseChangeSectionHom (algebraBaseMap F K) r'.a.torus.toGrp r'.t) =
      baseChangeSectionHom (algebraBaseMap F K) r.a.torus.toGrp r.t := by
  rw [rationalPoints.map_apply]
  change baseChangeSectionHom (algebraBaseMap F K) r'.a.torus.toGrp r'.t ≫
    ((BC).map (CommGroupScheme.groupHom φ.hom)).hom.hom = _
  rw [← baseChangeSectionHom_naturality, ← rationalPoints.map_apply, hφ]

/-- The strong image condition depends only on the stable class of the representative. -/
theorem hasStrongImage_of_stable_eq (M : DualModel F G L) (B : GaloisEllipticTriple F L)
    {r r' : StrongRepresentative F B.H} (h : r.stable = r'.stable)
    (hr : HasStrongImage M B r) : HasStrongImage M B r' := by
  obtain ⟨φ, g, hφ, hcmp⟩ := strongRepresentativeDescent r' r h.symm
  obtain ⟨x', hx', hx'j⟩ := (B.model.compare r'.a r.a ((TC).mapIso φ)).mp ⟨g, hcmp⟩
  obtain ⟨a, f, x, hadm, hcent⟩ := hr
  refine ⟨a, (TC).mapIso φ ≪≫ f, x * x'⁻¹,
    ⟨L.dual.mul_mem hadm.1 (L.dual.inv_mem (mem_dual_of_mem B hx')), fun z => ?_⟩, ?_⟩
  · change x * x'⁻¹ * B.model.embed r'.a (dualPullback r'.a a ((TC).map φ.hom ≫ f.hom) z) *
      (x * x'⁻¹)⁻¹ = M.embed a z
    rw [← dualPullback_comp r'.a r.a a]
    have e : x' * B.model.embed r.a (dualPullback r.a a f.hom z) * x'⁻¹ =
        B.model.embed r'.a (dualPullback r'.a r.a ((TC).map φ.hom)
          (dualPullback r.a a f.hom z)) := hx'j _
    calc x * x'⁻¹ * B.model.embed r'.a (dualPullback r'.a r.a ((TC).map φ.hom)
          (dualPullback r.a a f.hom z)) * (x * x'⁻¹)⁻¹
        = x * x'⁻¹ * (x' * B.model.embed r.a (dualPullback r.a a f.hom z) * x'⁻¹) *
          (x * x'⁻¹)⁻¹ :=
          (congrArg (fun m : ComplexGL L.n => x * x'⁻¹ * m * (x * x'⁻¹)⁻¹) e).symm
      _ = x * B.model.embed r.a (dualPullback r.a a f.hom z) * x⁻¹ := by group
      _ = M.embed a z := hadm.2 z
  · have key : rationalPoints.map (CommGroupScheme.groupHom ((TC).mapIso φ ≪≫ f).hom)
        (baseChangeSectionHom (algebraBaseMap F K) r'.a.torus.toGrp r'.t) =
        rationalPoints.map (CommGroupScheme.groupHom f.hom)
          (baseChangeSectionHom (algebraBaseMap F K) r.a.torus.toGrp r.t) := by
      rw [← map_baseChange_point r r' φ hφ, rationalPoints.map_apply, rationalPoints.map_apply,
        rationalPoints.map_apply]
      rfl
    show (((BC).obj G).pointCentralizer (rationalPoints.map ((BC).map a.inclusion)
      (rationalPoints.map (CommGroupScheme.groupHom ((TC).mapIso φ ≪≫ f).hom)
        (baseChangeSectionHom (algebraBaseMap F K) r'.a.torus.toGrp r'.t)))).IsRepresentedBy
          ((BC).map a.inclusion)
    rw [key]
    exact hcent

/-- A rational admissible transfer between arbitrary representatives of an endoscopic
class and of a strong class gives a regular pair over that strong class: descend both
representatives to the chosen ones and compare the dual embeddings. -/
theorem exists_comesFrom_of_transfer (M : DualModel F G L) (hqs : IsQuasiSplit G)
    (B : GaloisEllipticTriple F L) (w : EndoscopicClasses M B) (c : StrongClass F G)
    (β : StrongRepresentative F B.H) (hβ : β.stable = w.val.val)
    (r : StrongRepresentative F G) (hr : r.stable = c.val) (f : β.a.torus ≅ r.a.torus)
    (x : ComplexGL L.n) (hft : rationalPoints.map (CommGroupScheme.groupHom f.hom) β.t = r.t)
    (hadm : AdmissibleVia M B β.a r.a ((TC).mapIso f) x) :
    ∃ κ, ComesFrom M B w ⟨c, κ⟩ := by
  obtain ⟨φB, gB, hφB, hcB⟩ := strongRepresentativeDescent w.val.rep β
    (w.val.property.choose_spec.trans hβ.symm)
  obtain ⟨xB, hxB, hxBj⟩ := (B.model.compare w.val.rep.a β.a ((TC).mapIso φB)).mp ⟨gB, hcB⟩
  obtain ⟨φG, gG, hφG, hcG⟩ := strongRepresentativeDescent r c.rep
    (hr.trans c.property.choose_spec.symm)
  obtain ⟨yG, hyG, hyGj⟩ := (M.compare r.a c.rep.a ((TC).mapIso φG)).mp ⟨gG, hcG⟩
  let Φ : w.val.rep.a.torus ≅ c.rep.a.torus := φB ≪≫ f ≪≫ φG
  have hadm' : AdmissibleVia M B w.val.rep.a c.rep.a ((TC).mapIso Φ) (yG⁻¹ * x * xB⁻¹) := by
    refine ⟨L.dual.mul_mem (L.dual.mul_mem (L.dual.inv_mem hyG) hadm.1)
      (L.dual.inv_mem (mem_dual_of_mem B hxB)), fun z => ?_⟩
    change yG⁻¹ * x * xB⁻¹ * B.model.embed w.val.rep.a (dualPullback w.val.rep.a c.rep.a
      ((TC).map (φB.hom ≫ f.hom ≫ φG.hom)) z) * (yG⁻¹ * x * xB⁻¹)⁻¹ = M.embed c.rep.a z
    rw [Functor.map_comp, Functor.map_comp, ← dualPullback_comp w.val.rep.a β.a c.rep.a,
      ← dualPullback_comp β.a r.a c.rep.a]
    have e1 : xB * B.model.embed β.a (dualPullback β.a r.a ((TC).map f.hom)
        (dualPullback r.a c.rep.a ((TC).map φG.hom) z)) * xB⁻¹ =
        B.model.embed w.val.rep.a (dualPullback w.val.rep.a β.a ((TC).map φB.hom)
          (dualPullback β.a r.a ((TC).map f.hom)
            (dualPullback r.a c.rep.a ((TC).map φG.hom) z))) := hxBj _
    have e2 : x * B.model.embed β.a (dualPullback β.a r.a ((TC).map f.hom)
        (dualPullback r.a c.rep.a ((TC).map φG.hom) z)) * x⁻¹ =
        M.embed r.a (dualPullback r.a c.rep.a ((TC).map φG.hom) z) := hadm.2 _
    have e3 : yG * M.embed c.rep.a z * yG⁻¹ =
        M.embed r.a (dualPullback r.a c.rep.a ((TC).map φG.hom) z) := hyGj z
    calc yG⁻¹ * x * xB⁻¹ * B.model.embed w.val.rep.a (dualPullback w.val.rep.a β.a
          ((TC).map φB.hom) (dualPullback β.a r.a ((TC).map f.hom)
            (dualPullback r.a c.rep.a ((TC).map φG.hom) z))) * (yG⁻¹ * x * xB⁻¹)⁻¹
        = yG⁻¹ * x * xB⁻¹ * (xB * B.model.embed β.a (dualPullback β.a r.a ((TC).map f.hom)
            (dualPullback r.a c.rep.a ((TC).map φG.hom) z)) * xB⁻¹) *
            (yG⁻¹ * x * xB⁻¹)⁻¹ :=
          (congrArg (fun m : ComplexGL L.n => yG⁻¹ * x * xB⁻¹ * m * (yG⁻¹ * x * xB⁻¹)⁻¹)
            e1).symm
      _ = yG⁻¹ * (x * B.model.embed β.a (dualPullback β.a r.a ((TC).map f.hom)
            (dualPullback r.a c.rep.a ((TC).map φG.hom) z)) * x⁻¹) * yG := by group
      _ = yG⁻¹ * (yG * M.embed c.rep.a z * yG⁻¹) * yG := by rw [e2, e3]
      _ = M.embed c.rep.a z := by group
  obtain ⟨u, hu⟩ := exists_embed_conj_s M hadm'
  have hgal := embed_galois_conj_s M Φ hadm' hu
  have hG := hqs.isConnectedReductive
  have hfix := toScDual_mem_fixedDual M hG hgal
  refine ⟨⟨⟨toScDual _ u, hfix⟩, mem_kottwitzGroup M hG hgal hfix⟩, Φ, yG⁻¹ * x * xB⁻¹, u,
    ?_, hadm', hu, rfl⟩
  rw [← hφG, ← hft, ← hφB, rationalPoints.map_apply, rationalPoints.map_apply,
    rationalPoints.map_apply, rationalPoints.map_apply]
  rfl

end Representatives

/-! ### Ellipticity of transported choices -/

section Ellipticity

variable {F : Type} [Field F]

local notation "K" => AlgebraicClosure F
local notation "TC" => CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))

/-- Ellipticity passes along an isomorphism of the preimage tori defined over `F`. -/
theorem isEllipticTorus_of_isIso {G G' : GroupScheme (Spec (CommRingCat.of F))}
    (a : Choice F G) (a' : Choice F G') (θ : a'.scTorus ⟶ a.scTorus) [IsIso θ]
    (ha : IsEllipticTorus a) : IsEllipticTorus a' := by
  intro f' hf'
  let m : a.scLattice K →ₗ[ℤ] a'.scLattice K :=
    (AddMonoidHom.mk' (fun ν => ν ≫ (TC).map (inv θ))
      (fun _ _ => Preadditive.add_comp _ _ _ _ _ _)).toIntLinearMap
  have h0 : f'.comp m = 0 := ha _ (fun σ x => by
    change f' (scAction a σ x ≫ (TC).map (inv θ)) = f' (x ≫ (TC).map (inv θ))
    rw [← cocharacter_galois_comp (inv θ) σ x]
    exact hf' σ _)
  refine LinearMap.ext fun x' => ?_
  have hx : x' = (x' ≫ (TC).map θ) ≫ (TC).map (inv θ) := by
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp, IsIso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  rw [hx]
  exact LinearMap.congr_fun h0 (x' ≫ (TC).map θ)

/-- Composing a choice with an isomorphism of groups keeps the preimage torus up to a
canonical isomorphism, hence keeps ellipticity. -/
theorem isEllipticTorus_transport {G G' : GroupScheme (Spec (CommRingCat.of F))}
    (a : Choice F G) (e : G ≅ G') (ha : IsEllipticTorus a) :
    IsEllipticTorus (TransferCoefficient.transport a e) := by
  let u : (TransferCoefficient.transport a e).scPreimage ⟶ a.scPreimage :=
    Limits.pullback.map _ _ _ _ (𝟙 _) (𝟙 _) e.inv
      (by simp [TransferCoefficient.transport]) (by simp [TransferCoefficient.transport])
  have : IsIso u := by
    dsimp only [u]
    infer_instance
  let θ : (TransferCoefficient.transport a e).scTorus ⟶ a.scTorus := Additive.ofMul u
  have : IsIso θ := ⟨Additive.ofMul (inv u), congrArg Additive.ofMul (IsIso.hom_inv_id u),
    congrArg Additive.ofMul (IsIso.inv_hom_id u)⟩
  exact isEllipticTorus_of_isIso a _ θ ha

end Ellipticity

/-! ### Groups isomorphic to commutative group schemes -/

section Commutative

open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open scoped MatrixGroups

variable {F : Type} [Field F]

local notation "K" => AlgebraicClosure F

/-- In a commutative group scheme the centralizer of every section is the whole group. -/
theorem isRepresentedBy_id_of_comm {S : Scheme} (T : CommGroupScheme S)
    (x : 𝟙_ (Over S) ⟶ T.X) :
    (GroupScheme.pointCentralizer T.toGrp x).IsRepresentedBy (𝟙 T.toGrp) :=
  ⟨inferInstanceAs (Mono (𝟙 _)), range_eq_pointCentralizer T.toGrp (j := 𝟙 T.toGrp) x
    (fun _ c _ => SubgroupFunctor.mem_range.mpr ⟨c, by simp⟩)⟩

/-- A choice whose torus inclusion is an isomorphism represents the centralizer of each of
its rational points. -/
theorem centralizer_of_isIso {H : GroupScheme (Spec (CommRingCat.of F))} (b : Choice F H)
    [IsIso b.inclusion] (t : rationalPoints b.torus.toGrp) :
    (H.pointCentralizer (rationalPoints.map b.inclusion t)).IsRepresentedBy b.inclusion := by
  have h := Elliptic.isRepresentedBy_pointCentralizer_comp_iso (asIso b.inclusion) t
    (isRepresentedBy_id_of_comm b.torus t)
  rw [Category.id_comp] at h
  exact h

/-- Rational points are carried along a composite in two steps. -/
theorem map_comp_apply {G₁ G₂ G₃ : GroupScheme (Spec (CommRingCat.of F))} (f : G₁ ⟶ G₂)
    (g : G₂ ⟶ G₃) (x : rationalPoints G₁) :
    rationalPoints.map (f ≫ g) x = rationalPoints.map g (rationalPoints.map f x) := by
  change x ≫ (f ≫ g).hom.hom = (x ≫ f.hom.hom) ≫ g.hom.hom
  rw [Grp.comp_hom_hom, Category.assoc]

/-- The isomorphism of group schemes underlying an isomorphism of commutative group
schemes. -/
def groupIsoOf {S : Scheme} {T T' : CommGroupScheme S} (ψ : T ≅ T') : T.toGrp ≅ T'.toGrp where
  hom := CommGroupScheme.groupHom ψ.hom
  inv := CommGroupScheme.groupHom ψ.inv
  hom_inv_id := congrArg Additive.toMul ψ.hom_inv_id
  inv_hom_id := congrArg Additive.toMul ψ.inv_hom_id

/-- Rational points carried along an isomorphism and back. -/
theorem map_inv_map_hom {G₁ G₂ : GroupScheme (Spec (CommRingCat.of F))} (φ : G₁ ≅ G₂)
    (x : rationalPoints G₁) : rationalPoints.map φ.inv (rationalPoints.map φ.hom x) = x := by
  rw [← map_comp_apply, Iso.hom_inv_id, rationalPoints.map_apply]
  simp

/-- Base change of rational sections to the algebraic closure is injective. -/
theorem extendSection_injective [NumberField F] (H : GroupScheme (Spec (CommRingCat.of F))) :
    Function.Injective (extendSection F H K) := by
  intro x y h
  have : Epi (algebraBaseMap F K) :=
    inferInstanceAs (Epi (Spec.map (CommRingCat.ofHom (algebraMap F K))))
  apply Over.OverMorphism.ext
  have h1 : (toUnit _ ≫ x).left = (toUnit _ ≫ y).left := congrArg CommaMorphism.left h
  rw [Over.comp_left, Over.comp_left] at h1
  exact (cancel_epi (algebraBaseMap F K)).mp h1

/-- In a group isomorphic to a commutative group scheme, the geometric class of a rational
section determines the section. -/
theorem eq_of_classes_eq [NumberField F] {H : GroupScheme (Spec (CommRingCat.of F))}
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (φ : T.toGrp ≅ H)
    (t t' : SectionPoints F T.toGrp)
    (h : (ConjClasses.mk (extendSection F H K (rationalPoints.map φ.hom t)) :
        GeometricClass F H) = ConjClasses.mk (extendSection F H K (rationalPoints.map φ.hom t'))) :
    t = t' := by
  rw [ConjClasses.mk_eq_mk_iff_isConj] at h
  obtain ⟨c, hc⟩ := h
  have key : ∀ s : SectionPoints F T.toGrp, affinePointsMap (CommAlgCat.of F K) φ.inv
      (extendSection F H K (rationalPoints.map φ.hom s)) = extendSection F T.toGrp K s := by
    intro s
    rw [extendSection_map]
    exact affinePointsMap_iso_symm _ φ.symm _
  have hc' := congrArg (affinePointsMap (CommAlgCat.of F K) φ.inv) hc.eq
  rw [map_mul, map_mul, key, key] at hc'
  have hcomm : ∀ u v : (AlgebraicGeometry.algSpec (CommRingCat.of F)).obj
      (Opposite.op (CommAlgCat.of F K)) ⟶ T.X, u * v = v * u := fun u v => mul_comm u v
  exact extendSection_injective _ (mul_right_cancel ((hcomm _ _).trans hc'))

/-- `SL₂` is not isomorphic to a commutative group scheme: two unipotent rational matrices
do not commute. -/
theorem isEmpty_iso_comm [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F))) :
    IsEmpty (group F ≅ T.toGrp) := by
  refine ⟨fun φ => ?_⟩
  have hinj : Function.Injective (rationalPoints.map φ.hom) := fun a b h => by
    rw [← map_inv_map_hom φ a, ← map_inv_map_hom φ b, h]
  have key : ∀ x y : SectionPoints F (group F), x * y = y * x := by
    intro x y
    apply hinj
    rw [map_mul, map_mul]
    exact mul_comm (G := 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ T.X) _ _
  let u : SL(2, F) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  let v : SL(2, F) := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
  have h := key (rationalCoordinates.symm u) (rationalCoordinates.symm v)
  rw [← map_mul, ← map_mul] at h
  have h2 := congrArg (fun g : SL(2, F) => (g : Matrix (Fin 2) (Fin 2) F) 0 0)
    (rationalCoordinates.symm.injective h)
  norm_num [u, v, Matrix.mul_apply, Fin.sum_univ_two] at h2

end Commutative

/-! ### Involutions of `SL₂` and of the norm-one torus -/

section Involutions

open scoped MatrixGroups

/-- If `δ ∈ SL₂(R)` satisfies `δ² = I`, then its trace has square `4`. -/
theorem trace_sq_eq_four {R : Type*} [CommRing R] (δ : SL(2, R)) (h : δ ^ 2 = 1) :
    δ.val.trace ^ 2 = 4 := by
  have hd : δ.val.det = 1 := δ.property
  rw [Matrix.det_fin_two] at hd
  have h' : δ.val * δ.val = 1 := by
    have := congrArg (fun g : SL(2, R) => g.val) h
    simpa [sq] using this
  have h00 := congrFun (congrFun h' 0) 0
  have h11 := congrFun (congrFun h' 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h00 h11
  rw [Matrix.trace_fin_two]
  linear_combination h00 + h11 + 2 * hd

/-- A norm-one element with vanishing imaginary part is `±1`, hence squares to one. -/
theorem sq_eq_one_of_im_eq_zero {F : Type} [Field F] {d : F} (z : Torus d)
    (h : z.val.val.im = 0) : z ^ 2 = 1 := by
  apply embed_injective d
  have hm : (embed d z).val = !![z.val.val.re, z.val.val.im; d * z.val.val.im, z.val.val.re] :=
    rfl
  have hdet : (embed d z).val.det = 1 := (embed d z).property
  rw [hm, h, Matrix.det_fin_two_of] at hdet
  rw [map_pow, map_one]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, hm, h, Matrix.SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two] <;> linear_combination hdet

end Involutions

/-! ### The norm-one representatives -/

section Points

variable {F : Type} [Field F] [NumberField F] (d : F) [Fact (¬ IsSquare d)]

/-- The strong representative of `SL₂` given by a regular rational norm-one point of the
quadratic torus model `torusModel d`. -/
def torusRep (z : RegularPoints d) : StrongRepresentative F (group F) where
  a := (torusModel d).choice
  t := (rationalTorusEquiv d).symm z.val
  elliptic := by
    have := isIso_scToTorus (torusModel d)
    exact isEllipticTorus_normOne d (torusModel d).choice (Iso.refl _)
  centralizer := (torusModel d).centralizer z.val z.property

theorem torusRep_element (z : RegularPoints d) :
    (torusRep d z).element = rationalSection d z.val := rfl

/-- The geometric class of the norm-one representative is the class of the norm-one
matrix. -/
theorem torusRep_stable (z : RegularPoints d) :
    (torusRep d z).stable = geometric z.val := by
  change ConjClasses.mk (extendSection F (group F) _ (rationalSection d z.val)) = _
  unfold geometric
  congr 1
  exact (_root_.Langlands.Stabilization.Elliptic.SL2.coordinates F _).eq_symm_apply.mpr
    (coordinates_extendSection_rationalSection d z.val _)

end Points

/-! ### Torus data on a triple -/

section Data

variable {F : Type} [Field F] [NumberField F] {L : MatrixLGroup Gal(AlgebraicClosure F/F)}

local notation "K" => AlgebraicClosure F
local notation "TC" => CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))

/-- Data presenting the endoscopic group of a triple as the norm-one torus of `d`: an
elliptic choice whose torus inclusion is an isomorphism, an isomorphism of its torus with
the norm-one torus, and a dual element making this isomorphism admissible for the torus of
the model `torusModel d` of `SL₂`. -/
structure TorusData (M : DualModel F (group F) L) (B : GaloisEllipticTriple F L) (d : F)
    [Fact (¬ IsSquare d)] where
  b : Choice F B.H
  elliptic : IsEllipticTorus b
  isIso : IsIso b.inclusion
  torusIso : b.torus ≅ schemeTorus d
  x : ComplexGL L.n
  adm : AdmissibleVia M B b (torusModel d).choice ((TC).mapIso torusIso) x

variable {M : DualModel F (group F) L} {B : GaloisEllipticTriple F L} {d : F} [Fact (¬ IsSquare d)]

/-- The isomorphism of the norm-one torus with the endoscopic group. -/
def TorusData.groupIso (D : TorusData M B d) : (schemeTorus d).toGrp ≅ B.H :=
  haveI := D.isIso
  groupIsoOf D.torusIso.symm ≪≫ asIso D.b.inclusion

/-- The strong representative of the endoscopic group given by a norm-one point. -/
def TorusData.rep (D : TorusData M B d) (z : Torus d) : StrongRepresentative F B.H where
  a := D.b
  t := rationalPoints.map (CommGroupScheme.groupHom D.torusIso.inv)
    ((rationalTorusEquiv d).symm z)
  elliptic := D.elliptic
  centralizer := by
    have := D.isIso
    exact centralizer_of_isIso D.b _

theorem TorusData.rep_element (D : TorusData M B d) (z : Torus d) :
    (D.rep z).element = rationalPoints.map D.groupIso.hom ((rationalTorusEquiv d).symm z) :=
  (map_comp_apply _ _ _).symm

/-- The norm-one point of the endoscopic representative goes to the point of the
representative of `SL₂`. -/
theorem TorusData.map_rep_t (D : TorusData M B d) (z : RegularPoints d) :
    rationalPoints.map (CommGroupScheme.groupHom D.torusIso.hom) (D.rep z.val).t =
      (torusRep d z).t :=
  map_inv_map_hom (groupIsoOf D.torusIso.symm) _

/-- The endoscopic representative of a regular norm-one point has strongly regular image. -/
theorem TorusData.hasStrongImage (D : TorusData M B d) (z : RegularPoints d) :
    HasStrongImage M B (D.rep z.val) := by
  refine ⟨(torusModel d).choice, (TC).mapIso D.torusIso, D.x, D.adm, ?_⟩
  have key := map_baseChange_point (torusRep d z) (D.rep z.val) D.torusIso (D.map_rep_t z)
  have h := (torusRep d z).isRepresentedBy_baseChange
  rw [← key] at h
  exact h

/-- The endoscopic class of a regular norm-one point. -/
def TorusData.cls (D : TorusData M B d) (z : RegularPoints d) : EndoscopicClasses M B :=
  ⟨⟨(D.rep z.val).stable, D.rep z.val, rfl⟩,
    hasStrongImage_of_stable_eq M B (StrongClass.rep_stable ⟨_, D.rep z.val, rfl⟩).symm
      (D.hasStrongImage z)⟩

theorem TorusData.cls_geometric (D : TorusData M B d) (z : RegularPoints d) :
    (D.cls z).val.geometric = classVia D.groupIso ((rationalTorusEquiv d).symm z.val) := by
  change ConjClasses.mk (extendSection F B.H K (D.rep z.val).element) = _
  rw [D.rep_element]
  rfl

theorem TorusData.cls_injective (D : TorusData M B d) : Function.Injective D.cls := by
  intro z z' h
  have h' : (D.cls z).val.geometric = (D.cls z').val.geometric := by rw [h]
  rw [D.cls_geometric, D.cls_geometric] at h'
  exact Subtype.ext ((rationalTorusEquiv d).symm.injective
    (eq_of_classes_eq (schemeTorus d) D.groupIso _ _ h'))

end Data

/-! ### The torus transfer of a triple with torus data -/

section Transfer

variable {F : Type} [Field F] [NumberField F] {p : ∀ E : Quadratics F, Presentation E}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
  {M : DualModel F (group F) L} {B : GaloisEllipticTriple F L}

local notation "K" => AlgebraicClosure F

/-- A torus class comes from a pair over every strong class with the geometric class of its
norm-one point. -/
theorem TorusData.exists_comesFrom {d : F} [Fact (¬ IsSquare d)] (D : TorusData M B d)
    (z : RegularPoints d) (c : StrongClass F (group F)) (hc : c.val = geometric z.val) :
    ∃ κ, ComesFrom M B (D.cls z) ⟨c, κ⟩ :=
  exists_comesFrom_of_transfer M isQuasiSplit_group B (D.cls z) c (D.rep z.val) rfl
    (torusRep d z) ((torusRep_stable d z).trans hc.symm) D.torusIso D.x (D.map_rep_t z) D.adm

/-- No class of a torus triple comes from a pair with the unit of the Kottwitz group: the
pair also comes from the identity triple, so the correspondence of regular pairs would make
the norm-one torus isomorphic to `SL₂`. -/
theorem TorusData.not_comesFrom_one (hS : StrongIndexStatement)
    (hC : EndoscopicPairCorrespondenceStatement) (I : TraceIndex p) {d : F}
    [Fact (¬ IsSquare d)] (D : TorusData M B d) (w : EndoscopicClasses M B)
    (c : StrongClass F (group F)) (hc : ∃ t, c.geometric = I.cl t) :
    ¬ ComesFrom M B w ⟨c, 1⟩ := by
  intro h
  have hR := (principalTriple M isQuasiSplit_group).realizes_refl
  have h1 := comesFrom_neutralClass hS hC I M hR c hc
  obtain ⟨φ, -⟩ := ((hC M isQuasiSplit_group (simplyConnected_of_strongIndex hS I) ⟨c, 1⟩ _ _
    h1).1 B w).1.mp h
  exact (isEmpty_iso_comm (schemeTorus d)).false (φ ≪≫ D.groupIso.symm)

/-- The pairs from which a torus class comes: the strong class of its trace with the
nontrivial element of the Kottwitz group. -/
theorem TorusData.pair (hS : StrongIndexStatement) (hT : RegularTransferStatement)
    (hC : EndoscopicPairCorrespondenceStatement) (I : TraceIndex p)
    (e : EllipticTrace F ≃ StrongClass F (group F)) (he : ∀ t, (e t).geometric = I.cl t)
    {E : Quadratics F} [Fact (¬ IsSquare (p E).d)] (D : TorusData M B (p E).d)
    (z : RegularPoints (p E).d) (q : RegularPair F (group F)) :
    ComesFrom M B (D.cls z) q ↔ q.1 = e (I.tr ⟨E, z⟩) ∧ q.2 ≠ 1 := by
  have hc : (e (I.tr ⟨E, z⟩)).val = geometric z.val := (he _).trans (I.cl_spec E z)
  obtain ⟨κ, hκ⟩ := D.exists_comesFrom z _ hc
  have hκ1 : κ ≠ 1 := by
    rintro rfl
    exact D.not_comesFrom_one hS hC I _ _ ⟨_, he _⟩ hκ
  have huniq : ∀ q₁ q₂, ComesFrom M B (D.cls z) q₁ → ComesFrom M B (D.cls z) q₂ → q₁ = q₂ :=
    fun _ _ => (hT M isQuasiSplit_group (simplyConnected_of_strongIndex hS I) B (D.cls z)).unique
  constructor
  · intro hq
    rw [huniq _ _ hq hκ]
    exact ⟨rfl, hκ1⟩
  · obtain ⟨c, κ'⟩ := q
    rintro ⟨h1, h2⟩
    dsimp only at h1 h2
    subst h1
    obtain ⟨-, hcard⟩ := (hS F p I).2.2 E z (e (I.tr ⟨E, z⟩)).rep
      ((StrongClass.rep_stable _).trans hc)
    rw [((Nat.card_eq_two_iff' 1).mp hcard).unique h2 hκ1]
    exact hκ

/-- Every class of a torus triple is the class of a regular norm-one point: the point of a
representative is regular, since otherwise it would be an involution, and so would be the
rational matrix of the strong class it transfers to, whose trace is elliptic. -/
theorem TorusData.cls_surjective (hS : StrongIndexStatement) (hT : RegularTransferStatement)
    (I : TraceIndex p) (e : EllipticTrace F ≃ StrongClass F (group F))
    (he : ∀ t, (e t).geometric = I.cl t) {d : F} [Fact (¬ IsSquare d)] (D : TorusData M B d) :
    Function.Surjective D.cls := by
  intro w
  set r := w.val.rep with hr
  set x0 := rationalPoints.map D.groupIso.inv r.element with hx0
  have hx0' : rationalPoints.map D.groupIso.hom x0 = r.element :=
    map_inv_map_hom D.groupIso.symm _
  have hinj : ∀ {H : GroupScheme (Spec (CommRingCat.of F))} (a : StrongRepresentative F H),
      Function.Injective (rationalPoints.map a.a.inclusion) := by
    intro H a u v huv
    have : Mono a.a.inclusion.hom.hom := a.centralizer.1
    exact (cancel_mono a.a.inclusion.hom.hom).mp huv
  have hreg : ((rationalTorusEquiv d) x0).val.val.im ≠ 0 := by
    intro him
    have hz := sq_eq_one_of_im_eq_zero _ him
    have hx : x0 ^ 2 = 1 := by
      have := congrArg (rationalTorusEquiv d).symm hz
      rwa [map_pow, MulEquiv.symm_apply_apply, map_one] at this
    have hel : r.element ^ 2 = 1 := by
      rw [← hx0', ← map_pow (rationalPoints.map D.groupIso.hom), hx, map_one]
    obtain ⟨⟨s, κ⟩, hw, -⟩ := hT M isQuasiSplit_group (simplyConnected_of_strongIndex hS I) B w
    obtain ⟨f, -, -, hft, -⟩ := hw
    have ht : r.t ^ 2 = 1 := hinj r (by rw [map_pow, map_one]; exact hel)
    have hst : s.rep.element ^ 2 = 1 := by
      change (rationalPoints.map s.rep.a.inclusion s.rep.t) ^ 2 = 1
      rw [← hft, ← map_pow (rationalPoints.map s.rep.a.inclusion),
        ← map_pow (rationalPoints.map (CommGroupScheme.groupHom f.hom))]
      change rationalPoints.map s.rep.a.inclusion
        (rationalPoints.map (CommGroupScheme.groupHom f.hom) (r.t ^ 2)) = 1
      rw [ht, map_one, map_one]
    have hδ : rationalCoordinates s.rep.element ^ 2 = 1 := by
      rw [← map_pow rationalCoordinates, hst, map_one]
    have hcl : ConjClasses.mk ((_root_.Langlands.Stabilization.Elliptic.SL2.coordinates F K).symm
        (Matrix.SpecialLinearGroup.map (algebraMap F K) (rationalCoordinates s.rep.element))) =
          I.cl (e.symm s) := by
      rw [← (_root_.Langlands.Stabilization.Elliptic.SL2.coordinates F K).eq_symm_apply.mpr
          (coordinates_extendSection K s.rep.element),
        ← he, e.apply_symm_apply]
      exact s.rep_stable
    have htr := (I.rational (e.symm s) _).mp hcl
    apply (e.symm s).property
    rw [← htr, trace_sq_eq_four _ hδ]
    exact ⟨0, by ring⟩
  refine ⟨⟨_, hreg⟩, Subtype.ext (Subtype.ext (Eq.trans ?_ w.val.rep_stable))⟩
  change ConjClasses.mk (extendSection F B.H K (D.rep _).element) =
    ConjClasses.mk (extendSection F B.H K r.element)
  rw [D.rep_element, MulEquiv.symm_apply_apply, hx0']

/-- The torus transfer of a triple carrying torus data for the presentation of `E`. -/
def TorusData.transfer (hS : StrongIndexStatement) (hT : RegularTransferStatement)
    (hC : EndoscopicPairCorrespondenceStatement) (I : TraceIndex p)
    (e : EllipticTrace F ≃ StrongClass F (group F)) (he : ∀ t, (e t).geometric = I.cl t)
    {E : Quadratics F} [Fact (¬ IsSquare (p E).d)] (D : TorusData M B (p E).d) :
    TorusTransfer I e M B E where
  iso := D.groupIso
  classes := Equiv.ofBijective D.cls ⟨D.cls_injective, D.cls_surjective hS hT I e he⟩
  point z := D.cls_geometric z
  pair z q := D.pair hS hT hC I e he z q

end Transfer

/-! ### Torus data along equivalences of triples -/

section Equivalence

variable {F : Type} [Field F] [NumberField F] {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
  {M : DualModel F (group F) L}

local notation "K" => AlgebraicClosure F
local notation "TC" => CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))

/-- Torus data pass along a realization of one triple by another: the choice is composed
with the isomorphism of the endoscopic groups, and the dual element absorbs the two
conjugations relating the dual embeddings of the triples. -/
theorem TorusData.transport {A B : GaloisEllipticTriple F L} {d : F} [Fact (¬ IsSquare d)]
    (D : TorusData M A d) (e : A.H ≅ B.H) (x₁ : ComplexGL L.n) (h : A.Realizes B e x₁) :
    Nonempty (TorusData M B d) := by
  obtain ⟨⟨hx₁, -, -⟩, hR⟩ := h
  obtain ⟨c, f, hf, y, hy, hyc⟩ := hR D.b
  let b := TransferCoefficient.transport D.b e
  have hcmp : b.IsConjugationComparison K c 1 ((TC).mapIso f) := by
    change (BC).map (D.b.inclusion ≫ e.hom) ≫ (((BC).obj B.H).innerIso 1).hom =
      (BC).map (CommGroupScheme.groupHom f.hom) ≫ (BC).map c.inclusion
    rw [innerIso_one_hom, Category.comp_id, ← Functor.map_comp, hf]
  obtain ⟨w, hw, hwc⟩ := (B.model.compare b c ((TC).mapIso f)).mp ⟨1, hcmp⟩
  have hD := D.isIso
  have hb : IsIso b.inclusion := by
    change IsIso (D.b.inclusion ≫ e.hom)
    infer_instance
  refine ⟨{
      b := b
      elliptic := isEllipticTorus_transport D.b e D.elliptic
      isIso := hb
      torusIso := D.torusIso
      x := D.x * (w * y * x₁)⁻¹
      adm := ⟨?_, fun z => ?_⟩ }⟩
  · exact mul_mem D.adm.1 (inv_mem (mul_mem (mul_mem (mem_dual_of_mem B hw) (B.D.le hy)) hx₁))
  have h3 : D.x * A.model.embed D.b (dualPullback D.b (torusModel d).choice
      ((TC).map D.torusIso.hom) z) * D.x⁻¹ = M.embed (torusModel d).choice z := D.adm.2 z
  change D.x * (w * y * x₁)⁻¹ * B.model.embed b (dualPullback D.b (torusModel d).choice
    ((TC).map D.torusIso.hom) z) * (D.x * (w * y * x₁)⁻¹)⁻¹ = M.embed (torusModel d).choice z
  generalize dualPullback D.b (torusModel d).choice ((TC).map D.torusIso.hom) z = u at h3 ⊢
  have hz1 : dualPullback D.b c ((TC).map f.hom) (dualPullback c D.b ((TC).map f.inv) u) = u := by
    rw [dualPullback_comp, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      dualPullback_id]
  have h1 : y * (x₁ * A.model.embed D.b u * x₁⁻¹) * y⁻¹ =
      B.model.embed c (dualPullback c D.b ((TC).map f.inv) u) := by
    have h := hyc (dualPullback c D.b ((TC).map f.inv) u)
    dsimp only at h
    rw [hz1] at h
    exact h
  have h2 : w * B.model.embed c (dualPullback c D.b ((TC).map f.inv) u) * w⁻¹ =
      B.model.embed b u := by
    have h := hwc (dualPullback c D.b ((TC).map f.inv) u)
    rw [Functor.mapIso_hom] at h
    exact h.trans (congrArg (B.model.embed b) hz1)
  rw [← h3, ← h2, ← h1]
  group

end Equivalence

/-! ### Existence of a torus triple -/

section Existence

variable {F : Type} [Field F] [NumberField F] {p : ∀ E : Quadratics F, Presentation E}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)}

local notation "K" => AlgebraicClosure F
local notation "TC" => CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))

/-- Some triple carries torus data for the presentation of `E`. Take the strong class of a
regular norm-one point and the nontrivial element of its Kottwitz group; a triple and a
class coming from this pair exist by the existence of endoscopic pairs. The triple has no
dual roots, so its torus is the whole endoscopic group, and descending the strong
representative of the class to the norm-one representative identifies this torus with the
norm-one torus. -/
theorem exists_torusData (hS : StrongIndexStatement) (hX : EndoscopicPairExistenceStatement)
    (I : TraceIndex p) (e : EllipticTrace F ≃ StrongClass F (group F))
    (he : ∀ t, (e t).geometric = I.cl t) (M : DualModel F (group F) L) (E : Quadratics F)
    [Fact (¬ IsSquare (p E).d)] :
    ∃ A : GaloisEllipticTriple F L, Nonempty (TorusData M A (p E).d) := by
  obtain ⟨z⟩ := TransferCoefficient.nonempty_regularPoints (p E).nonsquare
  let c := e (I.tr ⟨E, z⟩)
  have hrz : c.rep.stable = geometric z.val :=
    (StrongClass.rep_stable c).trans ((he _).trans (I.cl_spec E z))
  obtain ⟨κ, hκ⟩ := exists_kottwitz_ne_one hS I c.rep
    ⟨I.tr ⟨E, z⟩, (StrongClass.rep_stable c).trans (he _)⟩
  obtain ⟨A, w, f, x, u, -, hadm, hs, hu⟩ :=
    hX M isQuasiSplit_group (simplyConnected_of_strongIndex hS I) ⟨c, κ⟩
  obtain ⟨⟨ht⟩, -⟩ := (hS F p I).2.2 E z c.rep hrz
  have := ((hS F p I).2.1 c.rep.a).2
  have hiso := isIso_inclusion_of_not_isDualRoot A w.val.rep.a
    (not_isDualRoot M A hadm hs (p E).d ht κ hκ hu)
  obtain ⟨φ, g, -, hcmp⟩ := strongRepresentativeDescent c.rep (torusRep (p E).d z)
    (hrz.trans (torusRep_stable (p E).d z).symm)
  obtain ⟨y, hy, hyj⟩ :=
    (M.compare c.rep.a (torusModel (p E).d).choice ((TC).mapIso φ)).mp ⟨g, hcmp⟩
  refine ⟨A, ⟨{
      b := w.val.rep.a
      elliptic := w.val.rep.elliptic
      isIso := hiso
      torusIso := f ≪≫ φ
      x := y⁻¹ * x
      adm := ⟨mul_mem (inv_mem hy) hadm.1, fun v => ?_⟩ }⟩⟩
  have e1 : x * A.model.embed w.val.rep.a (dualPullback w.val.rep.a c.rep.a ((TC).map f.hom)
      (dualPullback c.rep.a (torusModel (p E).d).choice ((TC).map φ.hom) v)) * x⁻¹ =
      M.embed c.rep.a (dualPullback c.rep.a (torusModel (p E).d).choice ((TC).map φ.hom) v) :=
    hadm.2 _
  have e2 : y * M.embed (torusModel (p E).d).choice v * y⁻¹ =
      M.embed c.rep.a (dualPullback c.rep.a (torusModel (p E).d).choice ((TC).map φ.hom) v) :=
    hyj v
  change y⁻¹ * x * A.model.embed w.val.rep.a (dualPullback w.val.rep.a
    (torusModel (p E).d).choice ((TC).map (f.hom ≫ φ.hom)) v) * (y⁻¹ * x)⁻¹ =
    M.embed (torusModel (p E).d).choice v
  rw [Functor.map_comp, ← dualPullback_comp w.val.rep.a c.rep.a (torusModel (p E).d).choice]
  calc y⁻¹ * x * A.model.embed w.val.rep.a (dualPullback w.val.rep.a c.rep.a ((TC).map f.hom)
        (dualPullback c.rep.a (torusModel (p E).d).choice ((TC).map φ.hom) v)) * (y⁻¹ * x)⁻¹
      = y⁻¹ * (x * A.model.embed w.val.rep.a (dualPullback w.val.rep.a c.rep.a
          ((TC).map f.hom) (dualPullback c.rep.a (torusModel (p E).d).choice
            ((TC).map φ.hom) v)) * x⁻¹) * y := by group
    _ = y⁻¹ * (y * M.embed (torusModel (p E).d).choice v * y⁻¹) * y := by rw [e1, e2]
    _ = M.embed (torusModel (p E).d).choice v := by group

/-- For every quadratic extension `E` some triple carries the torus transfer for `E`, and so
does every triple equivalent to it. -/
theorem torusTransfer_exists (hS : StrongIndexStatement) (hT : RegularTransferStatement)
    (hC : EndoscopicPairCorrespondenceStatement) (hX : EndoscopicPairExistenceStatement)
    (I : TraceIndex p) (e : EllipticTrace F ≃ StrongClass F (group F))
    (he : ∀ t, (e t).geometric = I.cl t) (M : DualModel F (group F) L) (E : Quadratics F) :
    ∃ A : GaloisEllipticTriple F L, ∀ B : GaloisEllipticTriple F L, A.Equivalent B →
      Nonempty (TorusTransfer I e M B E) := by
  have : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
  obtain ⟨A, ⟨D⟩⟩ := exists_torusData hS hX I e he M E
  refine ⟨A, fun B ⟨φ, x, h⟩ => ?_⟩
  obtain ⟨D'⟩ := D.transport φ x h
  exact ⟨D'.transfer hS hT hC I e he⟩

end Existence

end TorusTriple

/-- The torus triples exist, given the regular transfer, the correspondence of endoscopic
pairs and the existence of endoscopic pairs. -/
theorem torusTriples (hT : RegularTransferStatement) (hC : EndoscopicPairCorrespondenceStatement)
    (hX : EndoscopicPairExistenceStatement) : TorusTriplesStatement :=
  fun _ _ _ _ I e he _ M E => TorusTriple.torusTransfer_exists strongIndex hT hC hX I e he M E

/-- The transfer statement for `SL₂` follows from the regular transfer, the correspondence
and the existence of endoscopic pairs, and the regular coefficients. -/
theorem transfer_of_existence (hT : RegularTransferStatement)
    (hC : EndoscopicPairCorrespondenceStatement) (hK : RegularCoefficientStatement)
    (hX : EndoscopicPairExistenceStatement) : TransferStatement :=
  transfer_of hT hC hK (torusTriples hT hC hX)

end Langlands.Stabilization.Elliptic.GaloisTransfer.SL2
