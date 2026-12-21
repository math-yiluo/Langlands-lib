import Langlands.Endoscopy.Classical.TitsEvenFullParabolicProof
import Langlands.Endoscopy.Classical.TitsEvenFullTopology
import Langlands.Endoscopy.Classical.TitsEvenClassification
import Langlands.Endoscopy.Classical.TitsEvenFullGeometryProof
import Langlands.Endoscopy.Classical.TitsProductProof
import Langlands.Endoscopy.Classical.EvenOrthogonalLeviProof

/-! # Connected Levi transporters in the full even orthogonal group -/

noncomputable section
namespace Langlands.Endoscopy.ClassicalTits.Even
namespace FullTransport

open GenericIntertwining
open EvenOrthogonal (StandardFlag standardFlagStatement)
open EvenOrthogonal.MatrixModel (points standardParabolic standardParabolic_M)
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
attribute [local instance] SplitBC.padic_charZero
universe u v w

variable {n m : ℕ} {K : Type v} [Field K] [CharZero K]

theorem twice (a : Signed n) : (swapLast n).comp ((swapLast n).comp a) = a := by
  ext i
  · rfl
  · simp [Signed.comp, swapLast]

theorem swap_outside (m : ℕ) : outside .even (swapLast (m + 1)) := by
  have h : (swapLast (m + 1)).flips = {Fin.last m} := by
    ext i
    simp [Signed.flips, swapLast, Fin.ext_iff]
  exact ⟨rfl, by rw [h, Finset.card_singleton]⟩

section Transfer
variable {G : Type w} [Group G] [TopologicalSpace G] {A : Frame .even n K G}
  {D E H : Parabolic G} {L M N : Levi .even n} {g e : G} {a : Signed n}

def Factors (A : Frame .even n K G) (L M : Levi .even n) (D : Parabolic G)
    (g : G) (a : Signed n) : Prop :=
  A.Allows a ∧ L.Relative M a ∧
    ∃ y ∈ D.M ⊓ A.connected, A.read g = matrix .even K a * A.read y

omit [CharZero K] in
theorem factor_iff (hf : A.Faithful) {z : G} (hz : A.read z = matrix .even K a) :
    (∃ y ∈ D.M ⊓ A.connected, A.read g = matrix .even K a * A.read y) ↔
      z⁻¹ * g ∈ D.M ⊓ A.connected := by
  constructor
  · rintro ⟨y,hy,h⟩
    rw [← hz, ← hf.2.2] at h
    rwa [hf.1 h, inv_mul_cancel_left]
  · exact fun h => ⟨_,h,by rw [← hz, ← hf.2.2, mul_inv_cancel_left]⟩

omit [CharZero K] in
theorem carries_iff (he : A.CarriesConnected E H e) :
    A.CarriesConnected D E g ↔ A.CarriesConnected D H (e * g) := by
  have eq (x : G) : (e * g) * x * (e * g)⁻¹ = e * (g * x * g⁻¹) * e⁻¹ := by group
  unfold Frame.CarriesConnected at he
  simp only [Frame.CarriesConnected, eq, ← he]

variable {F : Type u} [Field F] [Algebra F K]

/-- Left multiplication by the lift of the last sign change gives a correspondence of
Levi cosets. The Tits product correction lies in the connected source Levi. -/
theorem transfer (h : A.Realizes L D F) (hm : M.Standard) (hn : N.Standard)
    (ht : A.Transport L M D E) (ht' : A.Transport L N D H) (hall : ∀ b, A.Allows b)
    (hw : M.Relative N (swapLast n)) (hw' : N.Relative M (swapLast n))
    (he : A.read e = matrix .even K (swapLast n)) :
    Factors A L M D g a ↔ Factors A L N D (e * g) ((swapLast n).comp a) := by
  by_cases ha : L.Relative M a
  · have hb := ha.comp hw
    obtain ⟨z,hz,_⟩ := ht a (hall _) ha
    obtain ⟨z',hz',_⟩ := ht' _ (hall _) hb
    obtain ⟨x,_,hx,_,_⟩ := (productLaw .even n F K G A L M N D h hm hn a _ ha hw).2.1
      z e z' hz he hz'
    have hmem : (Frame.eval h x (-1) : G) ∈ D.M ⊓ A.connected :=
      ⟨(Frame.eval h x (-1)).property, ((Frame.represents_eval h x).2.1 _).1⟩
    have eq : z'⁻¹ * (e * g) = (Frame.eval h x (-1) : G) * (z⁻¹ * g) := by
      calc
        _ = z'⁻¹ * (e * z) * (z⁻¹ * g) := by group
        _ = _ := by rw [hx, inv_mul_cancel_left]
    unfold Factors
    rw [factor_iff h.1 hz, factor_iff h.1 hz', eq, Subgroup.mul_mem_cancel_left _ hmem]
    exact ⟨fun f => ⟨hall _,hb,f.2.2⟩,fun f => ⟨hall _,ha,f.2.2⟩⟩
  · refine iff_of_false (fun h => ha h.2.1) (fun h => ha ?_)
    simpa only [twice] using h.2.1.comp hw'

theorem reflected (h : A.Realizes L D F) (hm : M.Standard) (hn : N.Standard)
    (ht : A.Transport L M D E) (ht' : A.Transport L N D H) (hall : ∀ b, A.Allows b)
    (hw : M.Relative N (swapLast n)) (hw' : N.Relative M (swapLast n))
    (he : A.read e = matrix .even K (swapLast n)) :
    (∃! a, Factors A L M D g a) ↔ ∃! b, Factors A L N D (e * g) b := by
  let σ : Equiv.Perm (Signed n) := ⟨(swapLast n).comp,(swapLast n).comp,twice,twice⟩
  exact σ.existsUnique_congr fun _ => transfer h hm hn ht ht' hall hw hw' he

end Transfer

section Special
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {d : F.Carrierˣ}

def incl (g : points m d) : fullPoints m d := ⟨g.val,g.property.1⟩

theorem two_neg {x y : fullPoints m d} (hx : x ∉ special m d) (hy : y ∉ special m d) :
    x * y ∈ special m d := by
  apply (mem_special_iff _).mpr
  change (x.val.val * y.val.val).det = 1
  rw [Matrix.det_mul, (notMem_special_iff x).mp hx, (notMem_special_iff y).mp hy,
    neg_mul_neg, one_mul]

variable [Algebra F.Carrier K] {r : K} {s t : StandardFlag m d}
  {D E : Parabolic (fullPoints m d)}

theorem special_levi (s : StandardFlag m d) :
    (standardParabolic F (stableFlag s)).M = (standardParabolic F s).M := by
  unfold stableFlag
  split
  · rename_i hs
    have eq := ((standardFlagStatement F.Carrier m d s).2.2.2.2.2.2.2 hs).2
    rw [standardParabolic_M, standardParabolic_M, eq]
  · rfl

theorem incl_mem (hr : r ^ 2 = algebraMap F.Carrier K d) (hD : D.M = fullM s)
    (x : points m d) :
    incl F x ∈ D.M ⊓ (fullFrame m d r hr).connected ↔
      x ∈ (standardParabolic F s).M ⊓ (frame m d r hr).connected := by
  rw [hD, ← special_levi F s]
  exact ⟨fun h => ⟨h.1,Subgroup.mem_top x⟩,fun h => ⟨h.1,x.property⟩⟩

theorem incl_carries (hr : r ^ 2 = algebraMap F.Carrier K d) (hD : D.M = fullM s)
    (hE : E.M = fullM t) (g : points m d) :
    (fullFrame m d r hr).CarriesConnected D E (incl F g) ↔
      (frame m d r hr).CarriesConnected (standardParabolic F s) (standardParabolic F t) g := by
  constructor
  · intro h x
    exact (incl_mem F hr hD x).symm.trans
      ((h (incl F x)).trans (incl_mem F hr hE (g * x * g⁻¹)))
  · intro h x
    have hs : incl F g ∈ (fullFrame m d r hr).connected := g.property
    have iff := Subgroup.mem_normalizer_iff.mp (Subgroup.le_normalizer hs) x
    have equiv (hx : x ∈ (fullFrame m d r hr).connected) :
        x ∈ D.M ⊓ (fullFrame m d r hr).connected ↔
        incl F g * x * (incl F g)⁻¹ ∈ E.M ⊓ (fullFrame m d r hr).connected := by
      let y : points m d := ⟨x.val,hx⟩
      exact (incl_mem F hr hD y).trans ((h y).trans (incl_mem F hr hE (g * y * g⁻¹)).symm)
    exact ⟨fun h => (equiv h.2).mp h,fun h => (equiv (iff.mpr h.2)).mpr h⟩

theorem all_allowed (hr : r ^ 2 = algebraMap F.Carrier K d) (a : Signed (m+1)) :
    (fullFrame m d r hr).Allows a := by
  intro _ h
  contradiction

theorem incl_factors (hr : r ^ 2 = algebraMap F.Carrier K d) (hD : D.M = fullM s)
    (hf : (fullFrame m d r hr).Faithful)
    (ht : (fullFrame m d r hr).Transport (fullLevel s r) (fullLevel t r) D E)
    (g : points m d) (a : Signed (m+1)) :
    Factors (fullFrame m d r hr) (fullLevel s r) (fullLevel t r) D (incl F g) a ↔
      Factors (frame m d r hr) (level s r) (level t r) (standardParabolic F s) g a := by
  constructor
  · rintro ⟨ha,hrel,y,hy,h⟩
    obtain ⟨z,hz,_,hc,_⟩ := ht a ha hrel
    have hzy : z * y = incl F g := hf.1 (by rw [hf.2.2,hz,h])
    have hconn : z ∈ (fullFrame m d r hr).connected :=
      (Subgroup.mul_mem_cancel_right _ hy.2).mp (hzy.symm ▸
        (show incl F g ∈ (fullFrame m d r hr).connected from g.property))
    have hp : Even a.flips.card := Nat.even_iff.mpr (by
      have hne : a.flips.card % 2 ≠ 1 := fun he => hc.mp hconn ⟨rfl,he⟩
      omega)
    let y' : points m d := ⟨y.val,hy.2⟩
    exact ⟨fun _ _ => hp,hrel,y',(incl_mem F hr hD y').mp hy,h⟩
  · rintro ⟨_,hrel,y,hy,h⟩
    exact ⟨all_allowed F hr a,hrel,incl F y,(incl_mem F hr hD y).mpr hy,h⟩

theorem on_special (hcl : ClassifiesStatement.{u,v}) (hg : FullGeometryStatement.{u,v})
    (hr : r ^ 2 = algebraMap F.Carrier K d) (hD : D.M = fullM s) (hE : E.M = fullM t)
    (g : fullPoints m d) (h : g ∈ special m d) :
    (fullFrame m d r hr).CarriesConnected D E g ↔
      ∃! a, Factors (fullFrame m d r hr) (fullLevel s r) (fullLevel t r) D g a := by
  let x : points m d := ⟨g.val,h⟩
  have hgeom := hg F m d K r hr s D hD
  exact (incl_carries F hr hD hE x).trans ((hcl F m d K r hr s t x).trans
    (existsUnique_congr (incl_factors F hr hD hgeom.1.1 (hgeom.2.2 t E hE) x)).symm)

end Special
end FullTransport

open FullTransport
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
attribute [local instance] SplitBC.padic_charZero
universe u v

/-- Determine the rational transporter in both components from the special case. -/
theorem fullClassifies_of_special (hcl : ClassifiesStatement.{u,v})
    (hg : FullGeometryStatement.{u,v}) :
    FullClassifiesStatement.{u,v} := by
  intro p _ F m d K _ _ _ r hr s t D E hD hE g
  by_cases h : g ∈ special m d
  · exact on_special F hcl hg hr hD hE g h
  let H := fullParabolic fullParabolicStatement F t.flip
  have hH : H.M = fullM t.flip := rfl
  have hs := hg F m d K r hr s D hD
  have ht := hg F m d K r hr t E hE
  have ht' := hg F m d K r hr t.flip H hH
  have hw := FullGeometry.flip_relative hr t.flip
  have hw' := FullGeometry.flip_relative hr t
  have htwice : t.flip.flip = t := by
    rcases t with ⟨c,_ | w⟩ <;> simp [EvenOrthogonal.StandardFlag.flip]
  rw [htwice] at hw
  obtain ⟨e,he,hcarry,hcomponent,_⟩ := ht.2.2 t.flip H hH _ (all_allowed F hr _) hw
  have hneg : e ∉ special m d := fun hc => hcomponent.mp hc (swap_outside m)
  have hprod := two_neg F hneg h
  exact (carries_iff hcarry).trans ((on_special F hcl hg hr hD hH _ hprod).trans
    (reflected hs.1 ht.1.2.1 ht'.1.2.1 (hs.2.2 t E hE) (hs.2.2 t.flip H hH)
      (all_allowed F hr) hw hw' he).symm)

/-- Rational transporters of connected standard Levis in the full orthogonal group. -/
theorem fullClassifies : FullClassifiesStatement.{u,v} :=
  fullClassifies_of_special classifies fullGeometry

end Langlands.Endoscopy.ClassicalTits.Even
