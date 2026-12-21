import Langlands.Representation.Tensor.Finite
import Langlands.Representation.Induction.BinaryProductTensor
import Langlands.Endoscopy.Classical.SplitBCLeviProof
import Langlands.Endoscopy.Classical.EvenOrthogonalLeviProof
import Langlands.Endoscopy.Classical.UnitaryLeviAction
import Langlands.Endoscopy.GenericIntertwining.ClassicalContinuationStatement

/-! # Inducing models on the standard Levi subgroups of the classical matrix models

The standard Levi subgroup of a classical group is a product
`M = GL_{n_1} × ⋯ × GL_{n_k} × G_-` of general linear groups and a classical group `G_-` of
the same family and smaller rank. A representation `π` of `M` has the inducing model
`(τ_k)_k, σ` when `π` is isomorphic to the external tensor product `τ_1 ⊠ ⋯ ⊠ τ_k ⊠ σ`
through the standard identification of `M` with the product.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open scoped Langlands.PadicField.CanonicalLocalField

universe u v w x y

/-- Through `e : (∏_k A_k) × H →* M`, the representation `π` of `M` is isomorphic to the
external tensor product of the representations `τ_k` of `A_k` and `σ` of `H`. -/
def IsBlockTensorModel {ι : Type x} {A : ι → Type y} [∀ k, Group (A k)] {H : Type y}
    [Group H] {M : Type y} [Group M] (e : ((k : ι) → A k) × H →* M)
    {V : Type v} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ M V)
    {W : ι → Type w} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k, Representation ℂ (A k) (W k))
    {U : Type w} [AddCommGroup U] [Module ℂ U] (σ : Representation ℂ H U) : Prop :=
  Nonempty (Representation.Equiv (π.comp e)
    (Langlands.Induction.BinaryTensor.external (Langlands.FiniteTensor.external τ) σ))

end Langlands.Endoscopy.GenericIntertwining

namespace Langlands.Endoscopy.SplitBC

open Langlands.Endoscopy.GenericIntertwining
open scoped Langlands.PadicField.CanonicalLocalField

universe u v w

/-- The representation `π` of the standard Levi subgroup
`M = ∏_{k ∈ c.ends} GL_{width k}(F) × G_{n - c.last}(F)` of `Sp_{2n}` or `SO_{2n+1}` has the
inducing model `(τ_k)_k, σ`: through the standard identification `LeviBlocks.leviEquiv`, `π`
is isomorphic to `(⊠_k τ_k) ⊠ σ`. -/
def IsInducingModel {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : Family) {n : ℕ}
    (c : EvenOrthogonal.Cuts n) {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (standardParabolic (b := b) F c).M V)
    {W : c.ends → Type w} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : c.ends, Representation ℂ (GL (Fin (c.width k)) F.Carrier) (W k))
    {U : Type w} [AddCommGroup U] [Module ℂ U]
    (σ : Representation ℂ (points b (n - c.last) F.Carrier) U) : Prop :=
  IsBlockTensorModel (LeviBlocks.leviEquiv (F := F.Carrier) c).toMulEquiv.toMonoidHom π τ σ

end Langlands.Endoscopy.SplitBC

namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel

open Langlands.Endoscopy.GenericIntertwining
open scoped Langlands.PadicField.CanonicalLocalField

universe u v w

/-- `e` is the block Levi product map of the flag `s` (as in `BlockLeviProductStatement`):
the entry `(coord i, coord j)` of `e (a, h)` is that of `s.cuts.blockAction a h`, where the
smaller group `SO_{2(m - c.last) + 2}` enters through `Comparison.specialEquiv`. -/
def IsBlockLeviProduct {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ}
    {d : F.Carrierˣ} (s : StandardFlag m d)
    (e : (s.cuts.Blocks F.Carrier × points (m - s.cuts.last) d) →* (standardParabolic F s).M) :
    Prop :=
  ∀ (a : s.cuts.Blocks F.Carrier) (h : special (m - s.cuts.last) d) (i j : Index m),
    (e (a, Comparison.specialEquiv (m - s.cuts.last) d h)).val.val.val (coord m i) (coord m j) =
      s.cuts.blockAction a h.val (Pi.single j 1) i

/-- `e` is the wing Levi product map of the flag `⟨c, some r⟩` (as in
`WingLeviProductStatement`): the entry `(coord i, coord j)` of `e a` is that of
`c.wingAction r a`. -/
def IsWingLeviProduct {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ}
    {d : F.Carrierˣ} (c : Cuts m) (r : {r : F.Carrier // r ^ 2 = d.val})
    (e : c.finish.Blocks F.Carrier →* (standardParabolic F (⟨c, some r⟩ : StandardFlag m d)).M) :
    Prop :=
  ∀ (a : c.finish.Blocks F.Carrier) (i j : Index m),
    (e a).val.val.val (coord m i) (coord m j) = c.wingAction r a (Pi.single j 1) i

/-- The representation `π` of the standard Levi subgroup
`M = ∏_{k ∈ c.ends} GL_{width k}(F) × SO_{2(m - c.last) + 2}(F)` of the flag `s` of the
quasi-split `SO_{2m+2}` has the inducing model `(τ_k)_k, σ`: through a block Levi product
map `e`, `π` is isomorphic to `(⊠_k τ_k) ⊠ σ`. -/
def IsBlockInducingModel {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ}
    {d : F.Carrierˣ} (s : StandardFlag m d) {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (standardParabolic F s).M V)
    {W : s.cuts.ends → Type w} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : s.cuts.ends, Representation ℂ (GL (Fin (s.cuts.width k)) F.Carrier) (W k))
    {U : Type w} [AddCommGroup U] [Module ℂ U]
    (σ : Representation ℂ (points (m - s.cuts.last) d) U) : Prop :=
  ∃ e, IsBlockLeviProduct F s e ∧ IsBlockTensorModel e π τ σ

/-- The representation `π` of the Levi subgroup `M = ∏_{k ∈ c.finish.ends} GL_{width k}(F)`
of the flag `⟨c, some r⟩` with a wing has the inducing model `(τ_k)_k`: through a wing Levi
product map `e`, `π` is isomorphic to `⊠_k τ_k`. -/
def IsWingInducingModel {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ}
    {d : F.Carrierˣ} (c : Cuts m) (r : {r : F.Carrier // r ^ 2 = d.val})
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (standardParabolic F (⟨c, some r⟩ : StandardFlag m d)).M V)
    {W : c.finish.ends → Type w} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : c.finish.ends, Representation ℂ (GL (Fin (c.finish.width k)) F.Carrier) (W k)) :
    Prop :=
  ∃ e, IsWingLeviProduct F c r e ∧
    Nonempty (Representation.Equiv (π.comp e) (Langlands.FiniteTensor.external τ))

end Langlands.Endoscopy.EvenOrthogonal.MatrixModel

namespace Langlands.Endoscopy.QuasiSplitUnitary

open Langlands.Endoscopy.GenericIntertwining
open scoped Langlands.PadicField.CanonicalLocalField

universe u v w w'

/-- The representation `π` of the standard Levi subgroup
`M = ∏_{k ∈ c.ends} GL_{width k}(E) × U_{n - c.last}` of the quasi-split unitary group of
`E/F` has the inducing model `(τ_k)_k, σ`: through `standardLeviEquiv`, `π` is isomorphic
to `(⊠_k τ_k) ⊠ σ`. -/
def IsInducingModel {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{w'} p)
    [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    [IsScalarTower (Padic p) F.Carrier E.Carrier] (b : SplitBC.Family) {n : ℕ}
    (c : EvenOrthogonal.Cuts n) {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (standardParabolic F E b c).M V)
    {W : c.ends → Type w} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : c.ends, Representation ℂ (GL (Fin (c.width k)) E.Carrier) (W k))
    {U : Type w} [AddCommGroup U] [Module ℂ U]
    (σ : Representation ℂ (points F E b (n - c.last)) U) : Prop :=
  IsBlockTensorModel (standardLeviEquiv F E b c).toMulEquiv.toMonoidHom π τ σ

end Langlands.Endoscopy.QuasiSplitUnitary
