import Langlands.Endoscopy.Classification.LocalPrincipalMatrixRays
import Langlands.Endoscopy.Classification.LocalPrincipalCutRayProof
import Langlands.Endoscopy.Classification.LocalPrincipalOrdinaryRayProof
import Langlands.Endoscopy.Classification.LocalPrincipalMatrixNormProof
import Langlands.Endoscopy.Classification.LocalPrincipalRationalChamberProof

/-! # Choosing levels and supports for principal matrix rays -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification
open Langlands.GeneralLinear Langlands.GroupScheme SimultaneousTransfer TwistedAubert
open HarmonicAnalysis BaseChange
open scoped Classical PointInstances
universe u v w i g r o a b d k m

variable {F : Type k} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {α : G ≅ G}

namespace PrincipalCuts

set_option maxHeartbeats 700000 in
theorem MatrixPowers.onRay
    {U : LocalGroup.{g}} {I : LocalGroup.{m}} {θ : MulAut U.X} {τ : MulAut I.X}
    {D : Descent U θ I τ} {e : OrbitModel U θ α} {t : Bool}
    {n : ℕ} {B : BlockShape n} {E : Type b} [Field E] [TopologicalSpace E] [IsTopologicalRing E]
    {ρ : U.X →* GeneralLinear n E} {c : Fin B.length → Eˣ} {X : ℕ → Set I.X}
    (h : MatrixPowers G D e t B ρ c X) (hρ : IsEmbedding ρ)
    (hu : ∀ u ∈ D.chart.U, ρ u ∈ B.unipotentSubgroup E)
    (hl : ∀ x, ρ (D.chart.i x) ∈ B.leviSubgroup E)
    (ht : if t then Function.Involutive θ else θ = 1)
    (z : Subgroup.center I.X) (hz : τ z.val = z.val)
    (hc : ρ (D.chart.i z.val) = B.blockScalar E c)
    (V : OpenSubgroup U.X) (φ : SchwartzBruhat I.X)
    (hs : ∀ᶠ n : ℕ in atTop, D.OnRay V φ (z.val ^ n) ((fun x => z.val ^ n * x) '' tsupport φ)) :
    ∀ᶠ n : ℕ in atTop, D.OnRay V φ (z.val ^ n) (X n) := by
  cases h with
  | ofCoordinates hm A f hf hv π w l hπ hg hpos hw hb hna hnb hscalar hx =>
    let R : U.X →ₜ* GeneralLinear n E := ⟨ρ,hρ.continuous⟩
    obtain ⟨hmatrix,htrans⟩ := matrixNormRay D _ A R f t hρ hf hu hl ht hv
    have hch := (rationalChamber A π w l hm hmatrix hg hπ hpos hw hb hna hnb).2
      inferInstance V φ (tsupport φ) (fun k => z.val ^ k) φ.hasCompactSupport
      (fun k j x _ => htrans z c π w hz hc hscalar k j x) hs
    exact hch.mono fun k hk => (hx k).symm ▸ hk.2

private theorem changeLevel {R : LocalGroup.{g}} {P : Ordinary.{g,r} R}
    {z : Subgroup.center P.levi.X} {φ : SchwartzBruhat P.levi.X}
    {incl : P.levi.X →* (connected R).X} {N : Subgroup (connected R).X}
    (hi : incl = (show P.levi.X →* (connected R).X from P.M.subtype)) (hN : N = P.U)
    (C : Jacquet.DeepLevel incl N P.weight z φ) :
    ∃ V : P.Level φ, V.a = z ∧ V.data.K = C.K ∧ V.preimage = C.preimage := by
  subst incl N
  exact ⟨⟨z,C⟩,rfl,rfl,rfl⟩

set_option maxHeartbeats 900000 in
theorem Ordinary.MatrixRay.level {R : LocalGroup.{g}} {P : Ordinary.{g,r} R}
    {D : P.Constant} {e : OrbitModel (connected R) 1 (Iso.refl G)}
    {z : Subgroup.center P.levi.X} {X : ℕ → Set P.levi.X}
    (h : MatrixRay.{g,r,b,k} D e z X) (φ : SchwartzBruhat P.levi.X) :
    ∃ V : P.Level φ, V.a = z ∧ IsCompact (V.preimage : Set P.levi.X) ∧
      ∀ᶠ n : ℕ in atTop, D.data.OnRay V.data.K φ (z.val ^ n) (X n) := by
  let := P.na
  have hδ : {x | P.weight x = 1} ∈ 𝓝 (1 : P.levi.X) := by
    have ho := HaarModulus.isOpen_ker_closedInverseHalfCharacter P.U P.closed P.M
      P.h.levi_le_normalizer
    refine mem_of_superset (ho.mem_nhds (x := 1) (Subgroup.one_mem _)) ?_
    intro x hx
    change HaarModulus.closedInverseHalfCharacter P.U P.closed P.M P.h.levi_le_normalizer x = 1 at hx
    change ((HaarModulus.closedInverseHalfCharacter P.U P.closed P.M P.h.levi_le_normalizer x :
      ℂˣ) : ℂ) = 1
    rw [hx, Units.val_one]
  cases h with
  | ofFixed B ρ σ hfix c hz hc hpow =>
    obtain ⟨a,ha,hlevel⟩ := Descent.ordinaryRay D.data B ρ σ hfix c ⟨_,hz⟩ hc
    have he : a = z := Subtype.ext (D.data.chart.inj (hfix.embedding.injective (ha.trans hz.symm)))
    subst a
    obtain ⟨j,V,_,hv,_,hs⟩ := (hlevel P.weight hδ φ).exists
    have hon := hpow.onRay hfix.embedding.isEmbedding
      (fun u hu => (hfix.radical u).mp hu) (fun x => (hfix.levi _).mp ⟨x,rfl⟩)
      rfl z rfl hz V.K φ
      ((hs (tsupport φ) φ.hasCompactSupport (fun _ hx => subset_tsupport φ hx)).mono fun _ h => h.1)
    have hi : D.data.chart.i.toMonoidHom =
        (show P.levi.X →* (connected R).X from P.M.subtype) := MonoidHom.ext D.diagonal
    obtain ⟨C,ha,hK,hpre⟩ := changeLevel (P := P) hi D.radical V
    exact ⟨C,ha,by rw [hpre]; exact hv,by rw [hK]; exact hon⟩

end PrincipalCuts

namespace PacketTable.GLComparison
open PrincipalCuts

set_option maxHeartbeats 1000000 in
theorem CutLevi.MatrixRay.level
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}
    {s : Cuts x.G.degree} {R : Y.CutLevi s}
    {e : OrbitModel (D.gl x).glGroup (D.gl x).twist α}
    {a : Subgroup.center R.M.X} {X : ℕ → Set R.M.X}
    (h : MatrixRay R e a X) (hs : reflect s = s) (φ : SchwartzBruhat R.M.X) :
    ∃ V : R.Level φ, V.a = a ∧ IsCompact (V.preimage : Set R.M.X) ∧
      ∀ᶠ n : ℕ in atTop, R.data.OnRay V.ambient φ (a.val ^ n) (X n) := by
  let := H.topology
  let := H.valuativeRel
  let := H.localField
  let A := Aubert.ActualCutComplex.shape s
  obtain ⟨ht,hl,hd,c,ha,hfix,hc,hpow⟩ := h
  obtain ⟨j,V,_,he,hv,hS⟩ := (cutRay s hs R ht hl hd c hfix hc φ).exists
  have heq : V.a = a := Subtype.ext (R.e.injective (he.trans ha.symm))
  refine ⟨V,heq,hv,?_⟩
  have hdiag (m : R.M.X) :
      Y.target.symm (R.data.chart.i m) = A.leviEmbedding E.Carrier (R.e m) := by
    rw [R.diagonal,Y.target.symm_apply_apply]
  have hscalar : Y.target.symm (R.data.chart.i a.val) = A.blockScalar E.Carrier c := by
    rw [hdiag, ha]
    rfl
  have htau : R.τ a.val = a.val := by
    have htw := R.data.chart.right 1 a.val
    change R.data.chart.j (1 * R.τ a.val) =
      R.data.chart.j 1 * (D.gl x).twist (R.data.chart.i a.val) at htw
    simp only [one_mul, R.data.inclusion, map_one] at htw
    have hval : R.data.chart.i a.val = Y.target (A.blockScalar E.Carrier c) :=
      Y.target.symm_apply_eq.mp hscalar
    apply R.data.chart.inj
    rw [htw, hval, ← Y.newTwist, hfix]
  apply hpow.onRay Y.target.symm.toHomeomorph.isEmbedding _ _ ht a htau hscalar V.ambient φ
  · have h := hS (tsupport φ) φ.hasCompactSupport (fun _ hx => subset_tsupport φ hx)
    rw [heq] at h
    exact h.mono fun _ hk => hk.1
  · intro u hu
    exact (R.radical (Y.target.symm u)).mp (by rw [Y.target.apply_symm_apply]; exact hu)
  · intro m
    exact ⟨R.e m, (hdiag m).symm⟩

set_option maxHeartbeats 1000000 in
/-- Choose levels separately, then intersect the eventual assertions over the finite Weyl set. -/
theorem matrixRays : MatrixRaysStatement.{u,v,w,i,g,r,o,a,b,d,k} := by
  intro W _ _ K B D x z p _ E H Y F _ _ _ _ _ G T _ _ _ _ _ _ α P L S N A M C J _ _
    h s hs φ ψ
  obtain ⟨a,w,X,Z,χ,ht,ho,hgeom⟩ := h s hs
  obtain ⟨U,hu,hU,hx⟩ := ht.level hs φ
  choose V hv hV hy using fun q : ↥(weyl x.G s) => (ho q).level (ψ q.val)
  refine ⟨U,V,χ,hU,hV,?_⟩
  filter_upwards [hx, eventually_all.mpr hy, hgeom] with n hn hq hg
  refine ⟨X n,fun q => Z q n,?_,?_,hg.1,?_⟩
  · rw [hu]
    exact hn
  · intro q
    rw [congrArg Subtype.val (hv q)]
    exact hq q
  · intro q
    rw [hu, hv q]
    exact hg.2 q

end PacketTable.GLComparison

end Langlands.Endoscopy.Classification
