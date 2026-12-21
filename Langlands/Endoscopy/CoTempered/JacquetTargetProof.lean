import Langlands.Endoscopy.CoTempered.JacquetTarget

/-! # Realizing a residual packet case with the same Weil labels -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil
open scoped Classical

universe u g r i o w t v k h a l
variable {W : Type w} {F F' : StarFactors.{u}}

private theorem transportGL (e : F' = F)
    (b : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)) (z : W)
    (h : matrixConstituents F.ρ = {b z}) :
    matrixConstituents F'.ρ = {StarFactors.transportNames e b z} := by
  cases e
  exact h

private theorem transportDim (e : F' = F)
    (b : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)) (z : W) :
    (StarFactors.transportNames e b z).1.val = (b z).1.val := by
  cases e
  rfl

private theorem baseDim {m n : ℕ+} (X : WeilArthurBlock F.F F.E m n) :
    X.base.1.val = m.val := by
  change Module.finrank ℂ (Fin m.val → ℂ) = m.val
  simp

private theorem dimOnBlocks {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {X : StarCaseData.{u,g,r,i,o,w} W} {T : StarKeyData X.D B p}
    (E : StarCaseRealization X T) {z : W × ℕ} (h : z ∈ X.φ₀) :
    X.dim z.1 = (E.basis z.1).1.val := by
  rw [E.blocks, ofFamily] at h
  obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp h
  change X.dim (E.label j) = (E.basis (E.label j)).1.val
  rw [E.dim, E.weil]
  exact (baseDim (F := X.D.factors) (E.block j)).symm

set_option maxHeartbeats 1800000 in
theorem jacquetTarget : JacquetTargetStatement.{u,g,r,i,o,w,t,v,k,h,a,l} := by
  intro good V _ _ K B J Λ S R W ok c y q L Z A cat N Q M range valid G aligned keep
  let names := StarFactors.transportNames M.factors c.blocks.basis
  have gl : matrixConstituents M.Y.factors.ρ = {names c.X.block} :=
    transportGL M.factors c.blocks.basis c.X.block c.blocks.gl
  -- Retention supplies an old occurrence even if the new length was absent.
  have dim : ∀ j, c.X.dim (Z.label j) = B.C.lDim ((B.P q.residual).block j) := by
    intro j
    obtain ⟨m, hm, _⟩ := keep (Z.label j) (B.C.arthurDim ((B.P q.residual).block j)) (by
      rw [Z.param, ofFamily]
      exact Multiset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    exact (dimOnBlocks c.blocks hm).trans
      (((transportDim M.factors c.blocks.basis (Z.label j)).symm.trans
        (congrArg (fun b => b.1.val) (aligned j))).trans
          (baseDim (F := M.Y.factors) (G.block j)))
  have degree : ((TableOcc.param L Z.occ).map fun z => c.X.dim z.1 * z.2).sum =
      M.Y.factors.n := by
    refine Eq.trans ?_ ((B.degree q.residual).trans M.U.degree₀)
    simp only [Z.param, ofFamily, ECR.Catalog.dimension, ECR.Parameter.blocks, ECR.Catalog.expand,
      G.good, Multiset.map_zero, zero_add, add_zero, Multiset.map_map]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro j _
    exact congrArg (· * _) (dim j)
  -- Realize the character on all Weil classes, since names need only be injective.
  obtain ⟨f, _, _, rc, _, labels⟩ := good cat M.U G (Equiv.refl _)
  let Y : StarCaseData.{u,g,r,i,o,w} W :=
    ⟨M.Y, TableOcc.param L Z.occ, fun z => f (names z), c.X.dim, c.X.block, degree, G.gl, G.co⟩
  have dimGL : c.X.dim c.X.block = M.Y.factors.h.val := by
    rw [M.factors]
    exact c.blocks.dimGL
  let E : StarCaseRealization Y M.U :=
    { good := G.good
      basis := names
      gl := gl
      dimGL := dimGL
      label := Z.label
      block := G.block
      identifies := G.identifies
      trivialDeligne := G.trivialDeligne
      dual := by
        intro j
        have h := G.dual j
        dsimp only [Y]
        cases he : M.Y.factors.lift <;> rw [he] at h <;> exact h
      weil := aligned
      dim := dim
      blocks := Z.param
      values := by
        intro j
        have v := rc.values j
        rw [labels] at v
        change f (names (Z.label j)) _ = _
        rw [show names (Z.label j) = (G.block j).base from aligned j]
        exact v
      parity := by
        intro l hl
        change (c.X.block, l) ∈ TableOcc.param L Z.occ at hl
        rw [Z.param, ofFamily] at hl
        obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hl
        obtain ⟨hb, he⟩ := Prod.mk.inj hj
        subst l
        apply G.parity j
        rw [gl, ← show names (Z.label j) = (G.block j).base from aligned j, hb] }
  have par : ∀ z n m, (z,n) ∈ Y.φ₀ → (z,m) ∈ Y.φ₀ → n % 2 = m % 2 := by
    intro z n m hn hm
    obtain ⟨n', hn', en⟩ := keep z n hn
    obtain ⟨m', hm', em⟩ := keep z m hm
    exact en.trans ((c.lengthParity z n' m' hn' hm').trans em.symm)
  let b : StarPacketCase R S W ok := ⟨y, q, N, ⟨Z.inducing, M.s⟩, Y, M.U, M.mark, valid, E, par⟩
  have len := congrArg (fun F : StarFactors => F.b.val) M.factors
  refine ⟨b, Z.swap E rfl, Z.swap_occ E rfl M.mark.inducing, rfl, HEq.rfl, rfl, HEq.rfl,
    rfl, rfl, rfl, M.factors, len,
    M.residual, M.generator, ?_⟩
  change _ ↔ B.C.goodType (B.P y).group (q.gl M.U.j)
  rw [M.place]
  exact A.good range

end Langlands.Endoscopy.CoTempered
