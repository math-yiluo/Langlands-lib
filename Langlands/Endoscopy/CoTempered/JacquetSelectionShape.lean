import Langlands.Endoscopy.CoTempered.JacquetSelection
import Langlands.Endoscopy.CoTempered.StarShape
import Langlands.Endoscopy.CoTempered.InitialWeilMatch

/-! # The Arthur shape of the selected smaller data in the original Weil labels -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil
open scoped Classical

universe u g r i o w t v k a l h

namespace JacquetSelection

section Model
variable {W : Type w} {F F' : StarFactors.{u}}

/-- A family of Weil-label models read on equal factors. -/
def transportModel {r : W → ℕ} (e : F' = F)
    (ρ : ∀ b, LRep nonarchimedean (weilSubgroup F.F F.E) (r b)) :
    ∀ b, LRep nonarchimedean (weilSubgroup F'.F F'.E) (r b) := by
  cases e
  exact ρ

theorem transportModel_deligne {r : W → ℕ} (e : F' = F)
    (ρ : ∀ b, LRep nonarchimedean (weilSubgroup F.F F.E) (r b))
    (h : ∀ b (d : SL₂), (ρ b).val (1,d) = 1) :
    ∀ b (d : SL₂), (transportModel e ρ b).val (1,d) = 1 := by
  cases e
  exact h

theorem shape_of_transportModel {r : W → ℕ} (e : F' = F)
    (ρ : ∀ b, LRep nonarchimedean (weilSubgroup F.F F.E) (r b)) {Δ : Multiset (W × ℤ × ℕ)}
    (h : InitialFamilyShape F'.F F'.E (associatedArtinRep F'.ψ₀) (transportModel e ρ) Δ) :
    InitialFamilyShape F.F F.E (associatedArtinRep F.ψ₀) ρ Δ := by
  cases e
  exact h

private theorem trivialWeil {M : ℕ} (φ : LRep nonarchimedean (weilSubgroup F.F F.E) M)
    (t : ∀ d : SL₂, φ.val (1,d) = 1) (w : weilSubgroup F.F F.E) :
    wdWeil (artinNorm F.F F.E) φ w = φ.val (w,1) := by
  change φ.val (w, (artinNorm F.F F.E).diagonal w) = _
  have he : ((w, (artinNorm F.F F.E).diagonal w) : weilSubgroup F.F F.E × SL₂) =
      (w,1) * (1, (artinNorm F.F F.E).diagonal w) := by simp
  rw [he, map_mul, t, mul_one]

/-- Two blocks with trivial Deligne factor and the same Weil class have the
same Weil traces. -/
theorem trace_of_base (matchWeil : InitialWeilMatchStatement.{u,w})
    (basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)) {m n m' n' : ℕ+}
    (β : WeilArthurBlock F.F F.E m n) (β' : WeilArthurBlock F.F F.E m' n') (z : W)
    (hβ : basis z = β.base) (hβ' : basis z = β'.base)
    (tβ : ∀ d : SL₂, β.φ.val (1,d) = 1) (tβ' : ∀ d : SL₂, β'.φ.val (1,d) = 1)
    (w : weilSubgroup F.F F.E) :
    Matrix.trace (β.φ.val (w,1)).val = Matrix.trace (β'.φ.val (w,1)).val := by
  have s : matrixConstituents (wdWeil (artinNorm F.F F.E) β.φ) = {basis z} := by
    rw [hβ]
    exact β.singleton
  have s' : matrixConstituents (wdWeil (artinNorm F.F F.E) β'.φ) = {basis z} := by
    rw [hβ']
    exact β'.singleton
  obtain ⟨P, P', hPP', hP'P, hP⟩ := (matchWeil basis β.simple β'.simple s s').mpr rfl
  have h := hP w
  rw [trivialWeil β.φ tβ, trivialWeil β'.φ tβ'] at h
  have e1 : Matrix.trace (β.φ.val (w,1)).val =
      Matrix.trace (P' * (P * (β.φ.val (w,1)).val)) := by
    rw [← Matrix.mul_assoc, hP'P, Matrix.one_mul]
  rw [e1, Matrix.trace_mul_comm, h, Matrix.mul_assoc, hPP', Matrix.mul_one]

/-- The trace condition of a model on a block, read on equal factors. -/
theorem transportModel_trace {r : W → ℕ} (e : F' = F)
    (matchWeil : InitialWeilMatchStatement.{u,w})
    (basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E))
    (ρ : ∀ b, LRep nonarchimedean (weilSubgroup F.F F.E) (r b)) {m n m' n' : ℕ+}
    (β : WeilArthurBlock F.F F.E m n) (β' : WeilArthurBlock F'.F F'.E m' n') (z : W)
    (hβ : basis z = β.base) (hβ' : StarFactors.transportNames e basis z = β'.base)
    (tβ : ∀ d : SL₂, β.φ.val (1,d) = 1) (tβ' : ∀ d : SL₂, β'.φ.val (1,d) = 1)
    (traces : ∀ w, Matrix.trace ((ρ z).val (w,1)).val = Matrix.trace (β.φ.val (w,1)).val)
    (w : weilSubgroup F'.F F'.E) :
    Matrix.trace ((transportModel e ρ z).val (w,1)).val = Matrix.trace (β'.φ.val (w,1)).val := by
  cases e
  change Matrix.trace ((ρ z).val (w,1)).val = _
  rw [traces w]
  exact trace_of_base matchWeil basis β β' z hβ hβ' tβ tβ' w

end Model

section Realization
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {y : Key K} {p : B.Presentation y} {W : Type w}

private theorem transportGL' {F F' : StarFactors.{u}} (e : F' = F)
    (b : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)) (z : W)
    (h : matrixConstituents F.ρ = {b z}) :
    matrixConstituents F'.ρ = {StarFactors.transportNames e b z} := by
  cases e
  exact h

private theorem transportDim' {F F' : StarFactors.{u}} (e : F' = F)
    (b : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)) (z : W) :
    (StarFactors.transportNames e b z).1.val = (b z).1.val := by
  cases e
  rfl

private theorem baseDim' {F : StarFactors.{u}} {m n : ℕ+} (X : WeilArthurBlock F.F F.E m n) :
    X.base.1.val = m.val := by
  change Module.finrank ℂ (Fin m.val → ℂ) = m.val
  simp

private theorem dimOnBlocks' {X : StarCaseData.{u,g,r,i,o,w} W} {T : StarKeyData X.D B p}
    (E : StarCaseRealization X T) {z : W × ℕ} (h : z ∈ X.φ₀) :
    X.dim z.1 = (E.basis z.1).1.val := by
  rw [E.blocks, ofFamily] at h
  obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp h
  change X.dim (E.label j) = (E.basis (E.label j)).1.val
  rw [E.dim, E.weil]
  exact (baseDim' (F := X.D.factors) (E.block j)).symm

private theorem signsOf (good : StarGoodBlocksStatement.{u,g,r,i,o,max u 1,t,v,k})
    (cat : BlockTraceCatalog B) {X : StarData.{u,g,r,i,o}} {U : StarKeyData X B p}
    (G : StarGoodBlocks U)
    (names : W ↪ IrreducibleBasis.{u,0} (weilSubgroup X.factors.F X.factors.E))
    (label : (B.P p.residual).I → W) (aligned : ∀ j, names (label j) = (G.block j).base) :
    ∃ f : W → ℕ → ℂ, ∀ j, f (label j) (B.C.arthurDim ((B.P p.residual).block j)) =
      B.sign p.residual U.inducingOcc (e j) := by
  obtain ⟨f, _, _, rc, _, labels⟩ := good cat U G (Equiv.refl _)
  refine ⟨fun z => f (names z), ?_⟩
  intro j
  have v := rc.values j
  rw [labels] at v
  change f (names (label j)) _ = _
  rw [aligned]
  exact v

/-- The realization of case data by good blocks with prescribed Weil labels. -/
def realizeGood {X : StarData.{u,g,r,i,o}} {U : StarKeyData X B p}
    (G : StarGoodBlocks U)
    (names : W ↪ IrreducibleBasis.{u,0} (weilSubgroup X.factors.F X.factors.E))
    (label : (B.P p.residual).I → W) (aligned : ∀ j, names (label j) = (G.block j).base)
    (w : W → ℕ) (z : W) (gl : matrixConstituents X.factors.ρ = {names z})
    (dimGL : w z = X.factors.h.val)
    (dim : ∀ j, w (label j) = B.C.lDim ((B.P p.residual).block j))
    (φ : Multiset (W × ℕ))
    (param : φ = ofFamily label (fun j => B.C.arthurDim ((B.P p.residual).block j)))
    (degree : (φ.map fun x => w x.1 * x.2).sum = X.factors.n)
    (f : W → ℕ → ℂ) (values : ∀ j, f (label j) (B.C.arthurDim ((B.P p.residual).block j)) =
      B.sign p.residual U.inducingOcc (e j)) :
    StarCaseRealization (⟨X, φ, f, w, z, degree, G.gl, G.co⟩ : StarCaseData.{u,g,r,i,o,w} W) U where
  good := G.good
  basis := names
  gl := gl
  dimGL := dimGL
  label := label
  block := G.block
  identifies := G.identifies
  trivialDeligne := G.trivialDeligne
  dual := by
    intro j
    have h := G.dual j
    dsimp only
    cases he : X.factors.lift <;> rw [he] at h <;> exact h
  weil := aligned
  dim := dim
  blocks := param
  values := values
  parity := by
    intro l hl
    change (z, l) ∈ φ at hl
    rw [param, ofFamily] at hl
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hl
    obtain ⟨hb, he⟩ := Prod.mk.inj hj
    subst l
    apply G.parity j
    rw [gl, ← aligned j, hb]

end Realization

section Smaller
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {T : JacquetTable B W}
    {y : Key K} {p : B.Presentation y} {Z : JacquetTarget.{g,r,i,o,w,t,v,k,h} p T.L}
    {A : JacquetRank c.T p} {cat : BlockTraceCatalog B} {N : p.Counts}
    {Q : StarSource (A.inducing cat) S Z.inducing} {δ : Λ} {m n : ℕ}

/-- The original Weil labels on the factors of the selected summand. -/
abbrev names (H : JacquetSelection c C T Z A N Q δ m n) :
    W ↪ IrreducibleBasis.{u,0} (weilSubgroup H.M.Y.factors.F H.M.Y.factors.E) :=
  StarFactors.transportNames H.M.factors c.blocks.basis

/-- Every Weil label of the smaller target is a label of the original realization. -/
theorem exists_label (H : JacquetSelection c C T Z A N Q δ m n) (j : (B.P p.residual).I) :
    ∃ j', c.blocks.label j' = Z.label j := by
  obtain ⟨m, hm, _⟩ := H.keep (Z.label j) (B.C.arthurDim ((B.P p.residual).block j)) (by
    rw [Z.param, ofFamily]
    exact Multiset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  rw [c.blocks.blocks, ofFamily] at hm
  obtain ⟨j', _, hj'⟩ := Multiset.mem_map.mp hm
  exact ⟨j', (Prod.mk.inj hj').1⟩

private theorem dim_label (H : JacquetSelection c C T Z A N Q δ m n) (j : (B.P p.residual).I) :
    c.X.dim (Z.label j) = B.C.lDim ((B.P p.residual).block j) := by
  obtain ⟨m, hm, _⟩ := H.keep (Z.label j) (B.C.arthurDim ((B.P p.residual).block j)) (by
    rw [Z.param, ofFamily]
    exact Multiset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  exact (dimOnBlocks' c.blocks hm).trans
    (((transportDim' H.M.factors c.blocks.basis (Z.label j)).symm.trans
      (congrArg (fun b => b.1.val) (H.aligned j))).trans
        (baseDim' (F := H.M.Y.factors) (H.G.block j)))

private theorem degree (H : JacquetSelection c C T Z A N Q δ m n) :
    ((TableOcc.param T.L Z.occ).map fun z => c.X.dim z.1 * z.2).sum = H.M.Y.factors.n := by
  refine Eq.trans ?_ ((B.degree p.residual).trans H.M.U.degree₀)
  simp only [Z.param, ofFamily, ECR.Catalog.dimension, ECR.Parameter.blocks, ECR.Catalog.expand,
    H.G.good, Multiset.map_zero, zero_add, add_zero, Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro j _
  exact congrArg (· * _) (dim_label H j)

private theorem dimGL (H : JacquetSelection c C T Z A N Q δ m n) :
    c.X.dim c.X.block = H.M.Y.factors.h.val := by
  rw [H.M.factors]
  exact c.blocks.dimGL

/-- The smaller case data at the selected summand: the multiset of the target,
the original standard dimensions and GL label, and signs from the good blocks. -/
def smallerData (H : JacquetSelection c C T Z A N Q δ m n)
    (good : StarGoodBlocksStatement.{u,g,r,i,o,max u 1,t,v,k}) :
    StarCaseData.{u,g,r,i,o,w} W :=
  ⟨H.M.Y, TableOcc.param T.L Z.occ,
    (signsOf good cat H.G (names H) Z.label H.aligned).choose, c.X.dim, c.X.block, degree H,
    H.G.gl, H.G.co⟩

/-- The realization of the smaller case data by the good blocks of the selected
summand, with the original Weil labels. -/
def smallerRealization (H : JacquetSelection c C T Z A N Q δ m n)
    (good : StarGoodBlocksStatement.{u,g,r,i,o,max u 1,t,v,k}) :
    StarCaseRealization (smallerData H good) H.M.U :=
  realizeGood H.G (names H) Z.label H.aligned c.X.dim c.X.block
    (transportGL' H.M.factors c.blocks.basis c.X.block c.blocks.gl) (dimGL H) (dim_label H)
    _ Z.param (degree H) _ (signsOf good cat H.G (names H) Z.label H.aligned).choose_spec

/-- The Arthur shape of the smaller data in a Weil-label model of the original
realization. -/
theorem shape (H : JacquetSelection c C T Z A N Q δ m n)
    (good : StarGoodBlocksStatement.{u,g,r,i,o,max u 1,t,v,k})
    (starShape : StarShapeStatement.{u,g,r,i,o,w,t,v,k})
    (direct : DirectSumLStatement.{u}) (matchWeil : InitialWeilMatchStatement.{u,w})
    (pres : B.Presents p.residual)
    (ρ : ∀ b, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (c.X.dim b))
    (deligne : ∀ b (d : SL₂), (ρ b).val (1,d) = 1)
    (traces : ∀ j w, Matrix.trace ((ρ (c.blocks.label j)).val (w,1)).val =
      Matrix.trace ((c.blocks.block j).φ.val (w,1)).val) :
    InitialFamilyShape c.X.D.factors.F c.X.D.factors.E (associatedArtinRep A.ψ₀) ρ
      (initialStrings (TableOcc.param T.L Z.occ)) := by
  have h := starShape direct (smallerRealization H good) pres
    (transportModel H.M.factors ρ) (transportModel_deligne H.M.factors ρ deligne) (by
      intro j w
      obtain ⟨j', hj'⟩ := exists_label H j
      have hw := c.blocks.weil j'
      have ht := traces j'
      rw [hj'] at hw ht
      exact transportModel_trace H.M.factors matchWeil c.blocks.basis ρ (c.blocks.block j')
        (H.G.block j) (Z.label j) hw (H.aligned j) (c.blocks.trivialDeligne j')
        (H.G.trivialDeligne j) ht w)
  exact shape_of_transportModel H.M.factors ρ h

end Smaller
end JacquetSelection
end Langlands.Endoscopy.CoTempered
